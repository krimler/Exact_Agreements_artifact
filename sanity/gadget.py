"""Opening-level check of the argument for Proposition 39 (Table 1).
Row actions: A0, A1 with a continuation that achieves X phi ("A1+"),
A1 with one that does not ("A1-"), B, C.  Column actions: L, R, Z.
The task is realizable iff "A1+" is available."""
import itertools
def wins(r, c):
    tau = {'A1+': 1, 'A1-': 0}.get(r)
    LR = c in 'LR'
    g1 = (r == 'B' and c == 'L') or (r == 'C' and c == 'R') or (LR and (r == 'A0' or (tau == 1)))
    g2 = (r == 'A0') or (r in ('A1+', 'A1-') and LR)
    return bool(g1), bool(g2)
def subsets(xs):
    return [frozenset(s) for k in range(1, len(xs)+1) for s in itertools.combinations(xs, k)]
for realizable in (True, False):
    rows = ['A0', 'A1-', 'B', 'C'] + (['A1+'] if realizable else [])
    cols = ['L', 'R', 'Z']
    F1 = lambda X2: frozenset(r for r in rows if all(wins(r, c)[0] for c in X2))
    F2 = lambda X1: frozenset(c for c in cols if all(wins(r, c)[1] for r in X1))
    agr = [(X1, X2) for X1 in subsets(rows) for X2 in subsets(cols) if X1 == F1(X2) and X2 == F2(X1)]
    expected = [(frozenset({'A0', 'A1+'}), frozenset({'L', 'R'}))] if realizable else []
    assert agr == expected, agr
    assert not F1(frozenset(cols)) and not F2(frozenset(rows))            # nobody enforces its goal
    for r, c in itertools.product(rows, cols):                              # no secure winning profile
        if all(wins(r, c)):
            assert any(wins(r2, c)[0] and not wins(r2, c)[1] for r2 in rows)
    if realizable:                                                          # constant profile (A0, L) is admitted and wins
        assert all(wins('A0', 'L')) and 'A0' in agr[0][0] and 'L' in agr[0][1]
    print('realizable' if realizable else 'unrealizable', '->', [tuple(sorted(x) for x in a) for a in agr])
print('gadget argument confirmed at the opening level')
