"""Bracket the finite construction's rate and exclude the real seventh cyclotomic field."""

import argparse
from itertools import product
from math import isqrt
from pathlib import Path
import runpy
import tempfile
from types import FunctionType

from replay import DEN, NUM, inputs


def exclude_cubics():
    # A monic cubic with roots r, -x, -y where 0 < x,y <= r and 13/4 < r < 10/3.
    tried = 0
    possible = []
    for a, b, d in product(range(-3, 4), range(-11, 0), range(-37, 0)):
        tried += 1
        if 13**3 + 4*13**2*a + 16*13*b + 64*d >= 0:
            continue
        if 1000 + 300*a + 90*b + 27*d <= 0:
            continue
        delta = a*a*b*b - 4*b**3 - 4*a**3*d - 27*d*d + 18*a*b*d
        if delta > 0:
            assert isqrt(delta)**2 != delta, (a, b, d, delta)
            possible.append(delta)
    assert tried == 2849 and len(possible) == 16
    print('Monic cubics checked', tried)
    print('Positive discriminants after the endpoint tests', sorted(possible))
    print('PASS none is a square')


def rounded_solvers(checker):
    floor = checker['solve']
    scale = checker['U']
    assert scale == 10**60
    # A separate copy with negative scale computes upper bounds with reversed sign.
    # Python gives (a*b)//(-S) = -ceil(a*b/S) for a,b >= 0 and S > 0.
    ceil_neg = FunctionType(floor.__code__, dict(floor.__globals__, U=-scale))
    return floor, ceil_neg, scale


def bracket(directory, doc):
    checker = runpy.run_path(str(directory / 'iter_check.py'))
    checker['laws']()
    masses = checker['physical'](doc)
    floor, ceil_neg, scale = rounded_solvers(checker)
    assert 13 * DEN < 4 * NUM < 4 * (NUM + 1)
    assert 3 * (NUM + 1) < 10 * DEN
    for num in (NUM, NUM + 1):
        lo = floor(doc, masses, num, DEN, 51, False)[0][0] - scale
        hi = -ceil_neg(doc, masses, num, DEN, 51, False)[0][0] - scale
        assert lo <= hi and (lo > 0 if num == NUM else hi < 0)
        print(f'{num}/{DEN}  excess in units of 1e-60  [{lo}, {hi}]')
    print('PASS root strictly between the two endpoints for this construction')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument('local', type=Path, nargs='?')
    args = parser.parse_args()
    exclude_cubics()
    with tempfile.TemporaryDirectory() as td:
        work = Path(td)
        _, data = inputs(work, args.local)
        bracket(work, data)
