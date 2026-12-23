"""Compare the powers retained and annihilated by the cosine kernel on fresh codes."""

from itertools import combinations

import numpy as np

from signatures import CORE, EXTRA, MODES, power
from phase import balls
from validate import FIRST, evaluate, fit, sample


def main():
    seen = {power(np.r_[CORE, x, y])[2]
            for x, y in combinations(sorted(EXTRA), 2) if y not in balls([x])[0]}
    retain = np.array(['3' not in m for m in MODES])
    hidden = np.array([set(m) == set('123') for m in MODES])
    assert [sum(retain), sum(~retain), sum(hidden)] == [20, 35, 10]
    groups = [retain, ~retain, hidden, np.ones(len(MODES), dtype=bool)]
    training = list(sample(704367, seen, training=True))
    fits = []
    for code in training:
        coef = np.zeros((len(groups), len(MODES)))
        for row, mask in zip(coef, groups, strict=True):
            row[mask] = fit(np.c_[code[:, :FIRST], code[:, FIRST:][:, mask]])
        fits.append(coef)
    # Exclude all distance profiles from the three earlier tests.
    for seed in (704368, 704370, 704371):
        list(sample(seed, seen))
    n = 0
    totals = np.zeros((len(groups), 8))
    for data, coef in zip(sample(704372, seen), fits, strict=True):
        for total, row in zip(totals, coef, strict=True):
            result = evaluate(data, row)
            total += result['hits']
        n += result['pairs']
    print('New sample 704372, 4096 codes,', n, 'eligible pairs')
    print('Powers                 correct   ranking   after conflicts   after conflicts and triples')
    for name, row in zip(('No 3', 'Has 3', 'Has 1, 2 and 3', 'All'), totals, strict=True):
        print(f'{name:20} {row[4]:9.1f} {row[4]/n:9.3%} {row[5]/n:17.3%} {row[7]/n:29.3%}')
    print('Conflicts alone', f'{totals[0, 0]/n:.3%}')
    print('Conflicts then triples', f'{totals[0, 6]/n:.3%}')


if __name__ == '__main__':
    if not __debug__:
        raise RuntimeError('Enable assertions')
    main()
