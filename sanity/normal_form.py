"""Sanity check of the abstract statements added in Section 2 and Proposition 37,
on random one-round games (a strategy is an action, so the statements about
arbitrary strategy sets and win relations apply verbatim)."""
import itertools, random
random.seed(20261230)

def subsets(k):
    return [frozenset(s) for r in range(1, k+1) for s in itertools.combinations(range(k), r)]

def F(i, X, sizes, win):
    n = len(sizes)
    others = [list(X[j]) if j != i else [None] for j in range(n)]
    res = set()
    for u in range(sizes[i]):
        ok = True
        for prof in itertools.product(*others):
            p = list(prof); p[i] = u
            if not win[i][tuple(p)]:
                ok = False; break
        if ok: res.add(u)
    return frozenset(res)

def run(trials, n, common=False, top2=False):
    stats = dict(games=0, with_agreement=0, agreements=0)
    for _ in range(trials):
        sizes = [random.randint(1, 3) for _ in range(n)]
        profiles = list(itertools.product(*[range(k) for k in sizes]))
        if common:
            g = {p: random.random() < 0.6 for p in profiles}
            win = [g] * n
        else:
            win = [{p: random.random() < 0.6 for p in profiles} for _ in range(n)]
        if top2:
            win[1] = {p: True for p in profiles}
        full = [frozenset(range(k)) for k in sizes]
        tuples = list(itertools.product(*[subsets(k) for k in sizes]))
        compat = [X for X in tuples if all(X[i] <= F(i, X, sizes, win) for i in range(n))]
        agr = [X for X in tuples if all(X[i] == F(i, X, sizes, win) for i in range(n))]
        stats['games'] += 1; stats['agreements'] += len(agr); stats['with_agreement'] += bool(agr)
        leq = lambda X, Y: all(X[i] <= Y[i] for i in range(n))
        for X in agr:
            # Lemma 7(2): enforcing strategies are admitted
            for i in range(n):
                assert F(i, full, sizes, win) <= X[i]
            # Lemma 7(3): maximal among compatible tuples
            for Y in compat:
                assert not (leq(X, Y) and Y != X)
        for X, Y in itertools.combinations(agr, 2):
            assert not leq(X, Y) and not leq(Y, X)
        if common:   # Proposition 10
            for Y in compat:
                assert any(leq(Y, X) for X in agr)
        if top2:     # Proposition 37 (two agents, second goal true)
            enf1 = F(0, full, sizes, win)
            if enf1: assert agr == [(enf1, full[1])]
            else:    assert agr == []
    return stats

print('distinct goals, n=2 :', run(3000, 2))
print('distinct goals, n=3 :', run(600, 3))
print('common goal,   n=2 :', run(2000, 2, common=True))
print('common goal,   n=3 :', run(400, 3, common=True))
print('second goal true    :', run(3000, 2, top2=True))
print('all assertions passed')
