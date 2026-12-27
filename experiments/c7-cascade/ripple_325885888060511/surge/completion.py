from functools import cache
from collections import defaultdict
from reduced import Graph as Base


class Graph(Base):
    # Keep a separate expression for each number of occupied public blocks.
    # A call reserves its whole width even if the called word contains stars.
    @cache
    def parts(self, i):
        if i == self.wild:
            return {0: self.constant({(None, 0, (1,) * 4): 1})}
        op, args = self.nodes[i]
        bins = defaultdict(list)
        if op in ("call", "unturned"):
            return {args[0]: i}
        if op == "constant":
            assert all(d == 1 for d, x, n in args)
            return {1: i}
        if op == "product":
            for l, a in self.parts(args[0]).items():
                for r, b in self.parts(args[1]).items():
                    bins[l + r].append(self.combine(a, b))
        elif op == "sum":
            for j in args:
                for d, a in self.parts(j).items():
                    bins[d].append(a)
        else:
            assert op == "filter"
            child, flag = args
            p = self.parts(child)
            assert len(p) == 1 and next(iter(p.values())) == child
            return {next(iter(p)): i}
        return {d: self.union(xs) for d, xs in bins.items()}

    @cache
    def finish(self, k, i):
        out = []
        for d, node in self.parts(i).items():
            n = k - d
            assert n >= 0
            if n == 0:
                out.append(node)
                continue
            j = self.chosen[n]
            seed = self.constant(self.initial(n))
            pair = (
                seed
                if j < 0
                else self.union(self.put("unturned", (n, j, q)) for q in (0, 1))
            )
            for sign, tail in ((1, pair), (-1, seed), (0, self.wild)):
                out.append(self.combine(self.put("select", (node, sign)), tail))
        return self.union(out)

    @cache
    def filled(self, k, h, t):
        return [(w, self.finish(k, i)) for w, i in self.plan(k, h, t)]
