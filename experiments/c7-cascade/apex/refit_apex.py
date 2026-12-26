"""Rebuild the fitted pool using Summit's search inputs. Requires NumPy."""
from functools import cache
from pathlib import Path
from math import prod
import sys, json
import numpy as np

HERE = Path(__file__).resolve().parent
sys.path.insert(0, str(HERE))
sys.path.insert(0, str(HERE.parent / "summit"))
import refit as ref
from search_apex import (
    compute,
    pack,
    search,
    profile,
    align,
    freeze,
    s,
    layer2,
    decode,
    labels,
)
from search_surge import size


def fit(d, states, n, x, wide=False, co=1):
    b, m, step = states[n]
    search.setrate(x)
    g = ref.gradient(d, b, m, step)
    it = iter(step)
    opts = [list(row) for row in freeze(d["tables"])]
    C = ref.setup(d["fill"])
    opt = ref.optimizer(C, b, m, wide)
    slots = []
    for k, row in enumerate(d["menus"], 1):
        sens = []
        for j, (price, ix) in enumerate(row):
            h, t = opts[k - 1][next(it)]
            a = g[k, j]
            if a[0] > 1e-11:
                r = 1 + 2 * a[54] / a[0]
                out = opt(k, h, t, r)
                if "." in h and k > 1:
                    w = b[k - 1]
                    q = max(w, key=lambda i: ref.dot(w[i], (1, r)))
                    if q >= 0:
                        h = h.split(".")[0] + "." + str(q)
                if (h, out) not in opts[k - 1]:
                    opts[k - 1].append((h, out))
                a = co * a + (1 - co) * np.array(d["sensitivity"][k - 1][j])
            else:
                a = d["sensitivity"][k - 1][j]
            sens.append(list(a))
        slots.append(sens)
    H = opt(0, "end", freeze(d["terminal"]), 1.0)
    print("fit", sum(map(len, opts)), flush=True)
    return dict(d, tables=opts, sensitivity=slots, terminal=H)


def compact(d, p, prior):
    w = 0
    tables = []
    menus = []
    for k, (row, t) in enumerate(zip(d["menus"], d["tables"])):
        keys = sorted(
            set(i for u in p for i in u[w : w + len(row)])
            | set(range(len(prior[k]), len(t)))
        )
        w += len(row)
        while len(keys) < len(row):
            keys.append(next(i for i in range(len(t)) if i not in keys))
        tables.append([t[i] for i in keys])
        menus.append(
            [[r, [keys.index(i) for i in ix if i in keys] or [0]] for r, ix in row]
        )
    return dict(d, tables=tables, menus=menus)


def make_node(C, M):
    @cache
    def node(i):
        op, args = C.nodes[i]
        if op == "constant":
            return sum(n * s.z0**d * profile(a) for d, a, n in args)
        if op == "sum":
            return sum(node(v) for v in args)
        if op == "product":
            return node(args[0]) * node(args[1])
        if op == "select":
            return ref.select(node(args[0]), args[1])
        if op == "filter":
            return ref.filt(node(args[0]), args[1])
        v = M[args[:2]]
        if op == "unturned":
            v = np.moveaxis(v.reshape((3,) * 4), -1, 0).flatten()
        return align(v)[args[2]]

    return node


def enhance(d, bank, x, wide=0):
    search.setrate(x)
    b, m, step = bank
    C = ref.setup(d["fill"])
    g = ref.gradient(d, *bank, 17)
    ev = layer2(b)[0]
    get = make_node(C, m)

    def improve(k, h, ts, v):
        kind = decode(h)[0]
        close = kind in ("small", "base", "end")
        out = (
            list(ts)
            if close
            else [
                ts[0][1] if kind == "p" else None,
                ts[1] if kind != "d" else None,
                ts[2],
            ]
        )
        t = None if close else ts[0]
        keys = [labels(ev(t)) if t else {"*": 1.0} for t in out]

        def table(h, t):
            if kind == "end":
                return [(w, 1.0) for w in ref.words]
            return [(w, float(v @ get(i))) for w, i in C.filled(k, h, t)]

        def total(h, t):
            return sum(
                score * prod(c[a] for c, a in zip(keys, w)) for w, score in table(h, t)
            )

        before = total(h, t)
        if "." in h and k > 1:
            h = max(
                [h, kind] + [kind + "." + str(i) for i in range(len(b[k - 1]) - 1)],
                key=lambda tag: total(tag, t),
            )
        if not close and len(t) == 5:
            n = size(t[0])
            ix = list(range(len(b[n]) - 1))
            for j in (2, 3):
                z = t[j]
                choices = [z] + ix + [-1]
                if h == "p":
                    choices += [(i,) for i in ix]
                elif j == 3 and type(z) == tuple:
                    choices += [(i, z[1]) for i in ix]
                put = lambda i: t[:j] + (i,) + t[j + 1 :]
                z = max(choices, key=lambda i: total(h, put(i)))
                if h != "p" and j == 3 and z != -1:
                    a = z[0] if type(z) == tuple else z
                    z = max([z] + [(a, i) for i in ix], key=lambda i: total(h, put(i)))
                t = put(z)
        pub = total(h, t)
        tbl = table(h, t)
        fit = ref.customfit(b)
        for step in range(3):
            last = tuple(out)
            for i, u in enumerate(out):
                if not u:
                    continue
                c = ref.coef(tbl, keys, i)
                z = ref.shape(u)
                opts = ref.near(z) if wide and not step else [z]
                val, w = max(
                    [(ev(u), u)] + [fit(a, c) for a in opts],
                    key=lambda l: ref.dot(l[0], c),
                )
                keys[i] = labels(val)
                out[i] = w
            if last == tuple(out):
                break
        if kind == "p":
            t = (t[0], out[0], *t[2:])
        final = total(h, t)
        if not close:
            out[0] = t
        return (
            (h, tuple(a or old for a, old in zip(out, ts))),
            pub - before,
            final - pub,
        )

    opts = [list(row) for row in freeze(d["tables"])]
    scores = {}
    it = iter(step)
    sumgain = 0
    for k, row in enumerate(d["menus"], 1):
        for j, _ in enumerate(row):
            v = g[k, j]
            w = next(it)
            orig = np.array(d["sensitivity"][k - 1][j])
            scores[k, j] = v if v[0] > 1e-10 else orig
            if v[0] < 0.0002:
                continue
            cand, a, c = improve(k, *opts[k - 1][w], v / v[0])
            if cand not in opts[k - 1]:
                opts[k - 1].append(cand)
            gain = v[0] * (a + c)
            sumgain += gain
    print("gain", sumgain, flush=True)
    H = improve(0, "end", freeze(d["terminal"]), None)[0][1]
    sens = [
        [scores[k, j].tolist() for j in range(len(row))]
        for k, row in enumerate(d["menus"], 1)
    ]
    return dict(d, terminal=H, tables=opts, sensitivity=sens)


def trial(d, x, n, at):
    d = dict(d, rate=x, depth=n, hold=0)
    print("Trial", x, "depth", n, "sample", at, flush=True)
    m, p = compute(**d, checkpoints=[at])
    return d, m, p


def private(trial_data, at, x, blend=1.0, wide=False):
    d, m, p = trial_data
    return compact(fit(d, m, at, x, wide, blend), p, d["tables"])


def public(trial_data, at, x):
    d, m, p = trial_data
    return compact(enhance(d, m[at], x), p, d["tables"])


def selected(trial_data):
    d, _, p = trial_data
    return pack(d["terminal"], d["tables"], p, d["menus"], d["fill"])["tables"]


def rebuild():
    root = HERE.parent / "summit"
    initial = json.loads((root / "prefit.json").read_bytes())
    early = trial(initial, 3.258858790, 180, 140)
    pooled = trial(private(early, 140, 3.258858790), 3.258858791, 200, 160)
    # One branch widens the private search to neighboring tree shapes.
    wide = private(pooled, 160, 3.258858790, wide=True)
    extended = trial(wide, 3.258858790, 240, 180)
    direct = public(extended, 180, 3.258858792)
    first = selected(trial(direct, 3.258858792, 260, 260))
    # The other branch damps the updates and revisits a later state.
    stage = pooled
    for _ in range(3):
        narrowed = private(stage, 160, 3.258858791, 0.8)
        stage = trial(narrowed, 3.258858791, 180, 160)
    second = selected(stage)
    late = trial(narrowed, 3.2588587895, 350, 320)
    output = public(late, 320, 3.258858791)
    tables = [list(row) for row in output["tables"]]
    for other in (
        json.loads((root / "schedule.json").read_bytes())["tables"],
        first,
        second,
    ):
        for k, row in enumerate(freeze(other)):
            for entry in row:
                if entry not in tables[k]:
                    tables[k].append(entry)
    print("Merged options", sum(map(len, tables)))
    return dict(output, tables=tables, rate=3.2588587904, depth=445, hold=0, change=300)


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Supply a fresh output filename")
    out = rebuild()
    with open(sys.argv[1], "x") as fp:
        json.dump(out, fp, separators=(",", ":"))
