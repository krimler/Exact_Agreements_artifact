#!/usr/bin/env python3
"""Independent check of the decision procedure of Section 4.

Goals are given as explicit deterministic Emerson-Lei automata, so no LTL
translator is needed.  The script builds the selector game exactly as the
paper describes it, solves it (latest-appearance records + Zielonka's
algorithm), and then checks the answers in three independent ways.

1. Certificates.  The winner's strategy is fixed and every infinite path of
   the remaining graph is checked against the original Emerson-Lei condition
   by a search over strongly connected components.  This does not use the
   parity translation.  For a winning selector the generated menu tree is also
   checked against Definition 22 directly, with E_i and T_i evaluated from
   their definitions and not through the colours e_i.  The monitors of
   Definition 33 are compared with the menu test and the branch test of
   Definition 24 on random finite-state strategies.
2. Brute force.  For games whose goals depend on the first two rounds only,
   all agreements are enumerated from the equations X_i = F_i(X_-i), and
   existence and extension are compared with the selector game.
3. The scheduling example of Section 4 is replayed.

Standard library only.  Run:  python3 selector_check.py [seed]
"""
import itertools, random, sys
sys.setrecursionlimit(1000000)

# ----------------------------------------------------------------------------
# parity games (max priority seen infinitely often is even: player 0 wins)

def attractor(V, owner, succ, pred, target, player):
    A = set(target); strat = {}; count = {}; queue = list(target)
    while queue:
        v = queue.pop()
        for u in pred[v]:
            if u not in V or u in A:
                continue
            if owner[u] == player:
                A.add(u); strat[u] = v; queue.append(u)
            else:
                c = count.get(u)
                if c is None:
                    c = sum(1 for w in succ[u] if w in V)
                c -= 1; count[u] = c
                if c == 0:
                    A.add(u); queue.append(u)
    return A, strat

def zielonka(V, owner, prio, succ, pred):
    """returns [W0, W1, strategy0, strategy1] for the subgame on V"""
    if not V:
        return [set(), set(), {}, {}]
    d = max(prio[v] for v in V); p = d % 2
    U = {v for v in V if prio[v] == d}
    A, sA = attractor(V, owner, succ, pred, U, p)
    W = zielonka(V - A, owner, prio, succ, pred)
    res = [None] * 4
    if not W[1 - p]:
        strat = dict(W[2 + p]); strat.update(sA)
        for v in U:
            if owner[v] == p:
                strat[v] = next(w for w in succ[v] if w in V)
        res[p] = set(V); res[1 - p] = set(); res[2 + p] = strat; res[3 - p] = {}
        return res
    B, sB = attractor(V, owner, succ, pred, W[1 - p], 1 - p)
    W2 = zielonka(V - B, owner, prio, succ, pred)
    res[p] = W2[p]; res[1 - p] = W2[1 - p] | B; res[2 + p] = W2[2 + p]
    so = dict(W2[3 - p]); so.update(sB); so.update(W[3 - p]); res[3 - p] = so
    return res

# ----------------------------------------------------------------------------
# strongly connected components and the path check

def sccs(nodes, adj):
    """Tarjan, iterative.  adj[v] is a list of successors inside `nodes`."""
    index = {}; low = {}; onstack = set(); stack = []; out = []; counter = [0]
    for root in nodes:
        if root in index:
            continue
        work = [(root, 0)]
        index[root] = low[root] = counter[0]; counter[0] += 1
        stack.append(root); onstack.add(root)
        while work:
            v, i = work[-1]
            if i < len(adj[v]):
                work[-1] = (v, i + 1)
                w = adj[v][i]
                if w not in index:
                    index[w] = low[w] = counter[0]; counter[0] += 1
                    stack.append(w); onstack.add(w); work.append((w, 0))
                elif w in onstack:
                    low[v] = min(low[v], index[w])
            else:
                work.pop()
                if work:
                    u = work[-1][0]; low[u] = min(low[u], low[v])
                if low[v] == index[v]:
                    comp = set()
                    while True:
                        w = stack.pop(); onstack.discard(w); comp.add(w)
                        if w == v:
                            break
                    out.append(comp)
    return out

def find_path(start, edges_from, wanted):
    """Is there an infinite path from `start` whose set of colours seen
    infinitely often satisfies `wanted`?  edges_from(v) -> [(colours, v')].
    Returns such a set of colours, or None."""
    seen = {start}; todo = [start]; E = []
    while todo:
        v = todo.pop()
        for S, w in edges_from(v):
            E.append((v, S, w))
            if w not in seen:
                seen.add(w); todo.append(w)
    universe = sorted(set().union(*[S for _, S, _ in E]) if E else set(), key=repr)
    for r in range(len(universe) + 1):
        for B in itertools.combinations(universe, r):
            B = frozenset(B)
            if not wanted(B):
                continue
            adj = {v: [] for v in seen}; inner = []
            for v, S, w in E:
                if S <= B:
                    adj[v].append(w); inner.append((v, S, w))
            comp_of = {}
            for k, comp in enumerate(sccs(seen, adj)):
                for v in comp:
                    comp_of[v] = k
            union = {}
            for v, S, w in inner:
                if comp_of[v] == comp_of[w]:
                    union[comp_of[v]] = union.get(comp_of[v], frozenset()) | S
            # a component with an internal edge whose colours are exactly B
            if any(u == B for u in union.values()):
                return B
    return None

# ----------------------------------------------------------------------------
# Emerson-Lei games through latest-appearance records

def solve_el(inits, owner_of, edges_of, colours, acc, certify=True):
    """Player 0 wins a play iff acc(colours seen infinitely often).
    edges_of(v) -> [(colours, aux, v')]; aux is ignored by the solver.
    Returns (win, info): win[v] for v in inits, and the product for reuse."""
    colours = tuple(sorted(colours, key=repr))
    base = 0 if acc(frozenset()) else 1
    cache = {}
    def lar(pi, S):
        r = cache.get((pi, S))
        if r is None:
            if not S:
                r = (pi, base)
            else:
                cur = pi; pr = 0
                for c in sorted(S, key=repr):
                    p = cur.index(c)
                    cur = (c,) + cur[:p] + cur[p + 1:]
                    pr = max(pr, 2 * (p + 1) + (0 if acc(frozenset(cur[:p + 1])) else 1))
                r = (cur, pr)
            cache[(pi, S)] = r
        return r
    ids = {}; nodes = []; out = []
    def nid(x):
        i = ids.get(x)
        if i is None:
            i = len(nodes); ids[x] = i; nodes.append(x); out.append(None)
        return i
    todo = [nid((v, colours, 0)) for v in inits]
    while todo:
        i = todo.pop()
        if out[i] is not None:
            continue
        v, pi, _ = nodes[i]
        o = []
        for S, aux, v2 in edges_of(v):
            pi2, pr = lar(pi, S)
            j = nid((v2, pi2, pr)); o.append((S, aux, j))
            if out[j] is None:
                todo.append(j)
        out[i] = o
    N = len(nodes)
    owner = [owner_of(nodes[i][0]) for i in range(N)]
    prio = [nodes[i][2] for i in range(N)]
    succ = [sorted({j for _, _, j in out[i]}) for i in range(N)]
    pred = [[] for _ in range(N)]
    for i in range(N):
        for j in succ[i]:
            pred[j].append(i)
    W0, W1, s0, s1 = zielonka(set(range(N)), owner, prio, succ, pred)
    win = {v: ids[(v, colours, 0)] in W0 for v in inits}
    info = dict(nodes=nodes, out=out, owner=owner, ids=ids, s=(s0, s1), colours=colours)
    if certify:
        for v in inits:
            start = ids[(v, colours, 0)]; p = 0 if win[v] else 1
            def ef(i, p=p):
                if owner[i] == p:
                    j = (s0, s1)[p][i]
                    S = next(S for S, _, k in out[i] if k == j)
                    return [(S, j)]
                return [(S, j) for S, _, j in out[i]]
            bad = find_path(start, ef, (lambda B: not acc(B)) if p == 0 else acc)
            assert bad is None, ("certificate failed", v, p, bad)
    return win, info

# ----------------------------------------------------------------------------
# the game of Section 4

class Game:
    """acts[i]: actions of agent i.  goals[i]: (init, delta, col, acc) with
    delta[(z, a)] a state, col[(z, a)] a frozenset of colours and acc a
    predicate on the set of colours seen infinitely often.  machines: list of
    (agent, init, out, delta), Moore machines with out[s] an action."""
    def __init__(self, acts, goals, machines=()):
        self.acts = acts; self.n = len(acts); self.goals = goals
        self.machines = list(machines)
        self.letters = list(itertools.product(*acts))
        self._W = None

    # W_i: states from which agent i enforces its goal, announcing its action
    def W(self):
        if self._W is None:
            self._W = []
            for i, (init, delta, col, acc) in enumerate(self.goals):
                states = sorted({z for z, _ in delta}, key=repr)
                def owner_of(v):
                    return 0 if v[0] == 'z' else 1
                def edges_of(v, i=i, delta=delta, col=col):
                    if v[0] == 'z':
                        return [(frozenset(), frozenset(), ('x', v[1], x)) for x in self.acts[i]]
                    return [(col[(v[1], a)], frozenset(), ('z', delta[(v[1], a)]))
                            for a in self.letters if a[i] == v[2]]
                cols = set().union(*col.values()) if col else set()
                win, _ = solve_el([('z', z) for z in states], owner_of, edges_of, cols, acc)
                self._W.append({z for z in states if win[('z', z)]})
        return self._W

    def q0(self):
        return (tuple(g[0] for g in self.goals), tuple(m[1] for m in self.machines))

    def step(self, q, a):
        zs, es = q
        zs2 = tuple(self.goals[i][1][(zs[i], a)] for i in range(self.n))
        es2 = tuple(None if (s is None or m[2][s] != a[m[0]]) else m[3][(s, a)]
                    for m, s in zip(self.machines, es))
        return (zs2, es2)

    def labels(self):
        per = []
        for A in self.acts:
            opts = []
            for r in range(1, len(A) + 1):
                for M in itertools.combinations(A, r):
                    for d in M:
                        opts.append((frozenset(M), d))
            per.append(opts)
        return list(itertools.product(*per))

    def legal(self, q, lab):
        zs, es = q; W = self.W()
        for m, s in zip(self.machines, es):          # retention
            if s is not None and m[2][s] not in lab[m[0]][0]:
                return False
        for i in range(self.n):                      # exclusion
            for x in self.acts[i]:
                if x in lab[i][0]:
                    continue
                ok = False
                for a in self.letters:
                    if a[i] == x and all(a[j] in lab[j][0] for j in range(self.n) if j != i):
                        if self.goals[i][1][(zs[i], a)] not in W[i]:
                            ok = True; break
                if not ok:
                    return False
        return True

    def emit(self, q, lab, a):
        """colours of the game, and auxiliary colours for the direct check"""
        zs, es = q; S = set(); aux = set()
        for i in range(self.n):
            for c in self.goals[i][2][(zs[i], a)]:
                S.add(('g', i, c))
            live = any(m[0] == i and s is not None and m[2][s] == a[i]
                       for m, s in zip(self.machines, es))
            if a[i] != lab[i][1]:
                aux.add(('dep', i))
                if not live:
                    S.add(('e', i))
            if live:
                aux.add(('live', i))
        return frozenset(S), frozenset(aux)

    def beta(self, i, B):
        return self.goals[i][3](frozenset(c for (k, *r) in B if k == 'g' and r[0] == i for c in [r[1]]))

    def objective(self, B):                          # equation (selector)
        b = [self.beta(i, B) for i in range(self.n)]
        if all(b[i] or ('e', i) not in B for i in range(self.n)):
            return all(b)
        return True

    def definition22(self, B):                       # equation (path), from the definitions
        b = [self.beta(i, B) for i in range(self.n)]
        E = [('dep', i) not in B for i in range(self.n)]
        T = [('live', i) in B for i in range(self.n)]
        if all(b[i] or E[i] or T[i] for i in range(self.n)):
            return all(b)
        return True

    def colours(self):
        C = {('e', i) for i in range(self.n)}
        for i, g in enumerate(self.goals):
            for S in g[2].values():
                C |= {('g', i, c) for c in S}
        return C

    def edges_of(self, v):
        if v[0] == 'S':
            q = v[1]
            return [(frozenset(), frozenset(), ('O', q, lab))
                    for lab in self.labels() if self.legal(q, lab)]
        _, q, lab = v
        res = []
        for a in self.letters:
            if all(a[i] in lab[i][0] for i in range(self.n)):
                S, aux = self.emit(q, lab, a)
                res.append((S, aux, ('S', self.step(q, a))))
        return res

    def solve(self):
        """Does the selector win?  Certified in both cases; for a win the
        generated tree is also checked against Definition 22."""
        start = ('S', self.q0())
        win, info = solve_el([start], lambda v: 0 if v[0] == 'S' else 1,
                             self.edges_of, self.colours(), self.objective)
        if win[start]:
            out, owner, s0 = info['out'], info['owner'], info['s'][0]
            def ef(i):
                if owner[i] == 0:
                    return [(frozenset(), s0[i])]
                return [(S | aux, j) for S, aux, j in out[i]]
            i0 = info['ids'][(start, info['colours'], 0)]
            bad = find_path(i0, ef, lambda B: not self.definition22(B))
            assert bad is None, ("generated tree violates Definition 22", bad)
        return win[start], info

    def solve_direct(self):
        """The same game with the branch condition of Definition 22 as the
        objective: departures from defaults and live installations are
        colours of their own, and the colours e_i are not used."""
        start = ('S', self.q0())
        def edges(v):
            return [(frozenset(c for c in S | aux if c[0] != 'e'), frozenset(), w)
                    for S, aux, w in self.edges_of(v)]
        cols = {c for c in self.colours() if c[0] == 'g'}
        cols |= {('dep', i) for i in range(self.n)}
        cols |= {('live', m[0]) for m in self.machines}
        win, info = solve_el([start], lambda v: 0 if v[0] == 'S' else 1,
                             edges, cols, self.definition22)
        return win[start], info

# ----------------------------------------------------------------------------
# games decided after two rounds, and brute force over the equations

def two_round_game(acts, win, installed=()):
    """win[i][(a, b)]: does agent i win when the first two letters are a, b?
    installed: list of (agent, opening action, reply to the peer's opening)."""
    letters = list(itertools.product(*acts)); goals = []
    for i in range(2):
        delta = {}; col = {}
        for a in letters:
            delta[('r', a)] = ('m', a); col[('r', a)] = frozenset()
            for b in letters:
                delta[(('m', a), b)] = 'W' if win[i][(a, b)] else 'L'
                col[(('m', a), b)] = frozenset()
            delta[('W', a)] = 'W'; col[('W', a)] = frozenset({'w'})
            delta[('L', a)] = 'L'; col[('L', a)] = frozenset()
        # the root is the state 'r'
        delta = {(('r' if z == 'r' else z), a): t for (z, a), t in delta.items()}
        goals.append(('r', delta, col, lambda B: 'w' in B))
    machines = []
    for i, x0, reply in installed:
        out = {'s0': x0, 'end': acts[i][0]}; delta = {}
        for a in letters:
            delta[('s0', a)] = ('s', a[1 - i]); delta[('end', a)] = 'end'
            for y in acts[1 - i]:
                out[('s', y)] = reply[y]; delta[(('s', y), a)] = 'end'
        machines.append((i, 's0', out, delta))
    return Game(acts, goals, machines)

def brute_force(acts, win, installed=()):
    """Is there an agreement (containing the installed strategies)?  Reduced
    strategies: an opening action and a reply to the peer's opening."""
    S = []
    for i in range(2):
        S.append([(x0, dict(zip(acts[1 - i], rep)))
                  for x0 in acts[i] for rep in itertools.product(acts[i], repeat=len(acts[1 - i]))])
    def wins(i, u, v):                     # u: strategy of agent 0, v: of agent 1
        a = (u[0], v[0]); b = (u[1][v[0]], v[1][u[0]])
        return win[i][(a, b)]
    lose0 = [sum(1 << k for k, v in enumerate(S[1]) if not wins(0, u, v)) for u in S[0]]
    lose1 = [sum(1 << k for k, u in enumerate(S[0]) if not wins(1, u, v)) for v in S[1]]
    need = [0, 0]
    for i, x0, reply in installed:
        need[i] |= 1 << S[i].index((x0, dict(reply)))
    for X0 in range(1, 1 << len(S[0])):
        if X0 & need[0] != need[0]:
            continue
        X1 = sum(1 << k for k in range(len(S[1])) if lose1[k] & X0 == 0)
        if X1 == 0 or X1 & need[1] != need[1]:
            continue
        if sum(1 << k for k in range(len(S[0])) if lose0[k] & X1 == 0) == X0:
            return True
    return False

def one_round_game(acts, win):
    """any number of agents; win[i][a]: does agent i win when the opening is a?"""
    letters = list(itertools.product(*acts)); goals = []
    for i in range(len(acts)):
        delta = {}; col = {}
        for a in letters:
            delta[('r', a)] = 'W' if win[i][a] else 'L'; col[('r', a)] = frozenset()
            delta[('W', a)] = 'W'; col[('W', a)] = frozenset({'w'})
            delta[('L', a)] = 'L'; col[('L', a)] = frozenset()
        goals.append(('r', delta, col, lambda B: 'w' in B))
    return Game(acts, goals)

def brute_force_one_round(acts, win):
    n = len(acts)
    subsets = [[frozenset(c) for r in range(1, len(A) + 1) for c in itertools.combinations(A, r)]
               for A in acts]
    for X in itertools.product(*subsets):
        def F(i):
            peers = [X[j] if j != i else [None] for j in range(n)]
            return frozenset(x for x in acts[i]
                             if all(win[i][tuple(x if j == i else b[j] for j in range(n))]
                                    for b in itertools.product(*peers)))
        if all(F(i) == X[i] for i in range(n)):
            return True
    return False

# ----------------------------------------------------------------------------
# checking a given finite-state menu tree, and membership through monitors

def tree_graph(game, tree, candidate=None):
    """Reachable product of the game state with a tree machine
    (init, label, nxt).  With candidate = (agent, init, out, delta) only the
    plays that the candidate supports are followed.  Returns the start vertex,
    an edge function with all colours, and whether the candidate ever plays an
    omitted action at a supported retained history."""
    t0, label, nxt = tree
    start = (game.q0(), t0, None if candidate is None else candidate[1])
    omitted = [False]
    def ef(v):
        q, t, cs = v; lab = label[t]; res = []
        assert game.legal(q, lab), ("illegal label", q, lab)
        if candidate is not None and candidate[2][cs] not in lab[candidate[0]][0]:
            omitted[0] = True
        for a in game.letters:
            if not all(a[i] in lab[i][0] for i in range(game.n)):
                continue
            if candidate is not None and a[candidate[0]] != candidate[2][cs]:
                continue
            S, aux = game.emit(q, lab, a)
            cs2 = None if candidate is None else candidate[3][(cs, a)]
            res.append((S | aux, (game.step(q, a), nxt[(t, a)], cs2)))
        return res
    return start, ef, omitted

def tree_is_sound(game, tree):
    start, ef, _ = tree_graph(game, tree)
    return (find_path(start, ef, lambda B: not game.objective(B)) is None and
            find_path(start, ef, lambda B: not game.definition22(B)) is None)

def monitor_rejects(game, tree, candidate):
    """Does the monitor of the candidate's agent reject it?  Least-index
    assignment: agent i is charged if it is the least eligible agent."""
    i = candidate[0]
    start, ef, omitted = tree_graph(game, tree, candidate)
    def eligible(j, B):
        return not game.beta(j, B) and ('e', j) in B
    charged = find_path(start, ef, lambda B: eligible(i, B) and
                        not any(eligible(j, B) for j in range(i)))
    return omitted[0] or charged is not None

def automaton_rejects(game, tree, candidate):
    """The monitor of Definition 33, taken literally: the generating machine
    with two absorbing states.  'rej' emits the colour bot forever, 'acc'
    emits nothing, and the acceptance condition is Fin(bot) and not Reject_i.
    The peers are unrestricted.  Returns whether the candidate can produce a
    rejected play."""
    i = candidate[0]; t0, label, nxt = tree
    BOT = ('bot',)
    def ef(v):
        if v == 'rej':
            return [(frozenset({BOT}), 'rej')]
        if v == 'acc':
            return [(frozenset(), 'acc')]
        q, t, cs = v; lab = label[t]; res = []
        for a in game.letters:
            if a[i] != candidate[2][cs]:
                continue
            if all(a[j] in lab[j][0] for j in range(game.n)):
                S, _ = game.emit(q, lab, a)
                res.append((S, (game.step(q, a), nxt[(t, a)], candidate[3][(cs, a)])))
            elif a[i] not in lab[i][0]:
                res.append((frozenset(), 'rej'))
            else:
                res.append((frozenset(), 'acc'))
        return res
    def eligible(j, B):
        return not game.beta(j, B) and ('e', j) in B
    def rejected(B):
        return BOT in B or (eligible(i, B) and not any(eligible(j, B) for j in range(i)))
    return find_path((game.q0(), t0, candidate[1]), ef, rejected) is not None

def tree_from_strategy(game, info):
    """The menu tree generated by the selector's winning strategy: its states
    are the selector's vertices of the product, as in the proof that a
    winning selector yields a sound tree."""
    nodes, out, s0 = info['nodes'], info['out'], info['s'][0]
    start = info['ids'][(('S', game.q0()), info['colours'], 0)]
    label = {}; nxt = {}; todo = [start]
    while todo:
        v = todo.pop()
        if v in label:
            continue
        o = s0[v]; (_, q, lab) = nodes[o][0]; label[v] = lab
        inside = [a for a in game.letters if all(a[j] in lab[j][0] for j in range(game.n))]
        assert len(inside) == len(out[o])
        for a, (_, _, w) in zip(inside, out[o]):
            nxt[(v, a)] = w; todo.append(w)
        for a in game.letters:
            nxt.setdefault((v, a), v)        # arbitrary outside the menus
    return (start, label, nxt)

def random_machine(rng, game, agent, states):
    out = {s: rng.choice(game.acts[agent]) for s in range(states)}
    delta = {(s, a): rng.randrange(states) for s in range(states) for a in game.letters}
    return (agent, 0, out, delta)

def scheduling():
    acts = [[0, 1], [0, 1]]; letters = list(itertools.product(*acts))
    def goal():
        delta = {}; col = {}
        for a in letters:
            delta[('I', a)] = 'Work' if a == (0, 0) else 'Standby' if a == (1, 1) else 'Mismatch'
            col[('I', a)] = frozenset()
            delta[('Work', a)] = 'Work'
            col[('Work', a)] = frozenset({'A'} if a == (1, 0) else {'B'} if a == (0, 1) else ())
            delta[('Standby', a)] = 'Standby'; col[('Standby', a)] = frozenset({'A', 'B'})
            delta[('Mismatch', a)] = 'Mismatch'; col[('Mismatch', a)] = frozenset()
        return ('I', delta, col, lambda B: 'A' in B and 'B' in B)
    def word_machine(agent, prefix, loop):
        """Moore machine with output prefix . loop^omega, ignoring its input"""
        out = {}; delta = {}; k = len(prefix) + len(loop)
        for s in range(k):
            out[s] = (prefix + loop)[s]
            for a in letters:
                delta[(s, a)] = s + 1 if s + 1 < k else len(prefix)
        return (agent, 0, out, delta)
    installed = word_machine(0, [0], [1, 0, 0])
    g = Game(acts, [goal(), goal()], [installed])
    assert g.W() == [{'Standby'}, {'Standby'}]
    zero = (frozenset({0}), 0); full = frozenset({0, 1})
    assert g.legal(g.q0(), (zero, zero))
    won, _ = g.solve(); assert won
    def alternating(first):
        second = 'p01' if first == 'p10' else 'p10'
        label = {'open': (zero, zero), 'p10': ((full, 1), (full, 0)), 'p01': ((full, 0), (full, 1))}
        nxt = {}
        for a in letters:
            nxt[('open', a)] = first; nxt[('p10', a)] = 'p01'; nxt[('p01', a)] = 'p10'
        return ('open', label, nxt)
    t10 = alternating('p10'); t01 = alternating('p01')
    assert tree_is_sound(g, t10) and tree_is_sound(g, t01)
    # singleton menus 10, 01, 00 in a cycle keep the installation live
    one = lambda x: (frozenset({x}), x)
    label = {'open': (zero, zero), 0: (one(1), one(0)), 1: (one(0), one(1)), 2: (one(0), one(0))}
    nxt = {}
    for a in letters:
        nxt[('open', a)] = 0; nxt[(0, a)] = 1; nxt[(1, a)] = 2; nxt[(2, a)] = 0
    assert tree_is_sound(g, ('open', label, nxt))
    # membership
    replacement = word_machine(0, [0], [0, 1])
    old_default_2 = word_machine(1, [0], [0, 1])
    always_zero_2 = word_machine(1, [], [0])
    assert not monitor_rejects(g, t10, installed)
    assert monitor_rejects(g, t10, replacement)
    assert monitor_rejects(g, t10, always_zero_2)
    assert not monitor_rejects(g, t10, old_default_2)
    assert not monitor_rejects(g, t01, installed)
    assert not monitor_rejects(g, t01, replacement)
    assert monitor_rejects(g, t01, old_default_2)
    for tree in (t10, t01):
        for cand in (installed, replacement, old_default_2, always_zero_2):
            assert automaton_rejects(g, tree, cand) == monitor_rejects(g, tree, cand)
    # the play that starts with 11 wins, yet both monitors reject it
    opens_one = [word_machine(0, [], [1]), word_machine(1, [], [1])]
    assert all(automaton_rejects(g, t10, c) for c in opens_one)
    # memory: one looping Work state per goal, no opening, no installation
    def work():
        delta = {('Work', a): 'Work' for a in letters}
        col = {('Work', a): frozenset({'A'} if a == (1, 0) else {'B'} if a == (0, 1) else ())
               for a in letters}
        return ('Work', delta, col, lambda B: 'A' in B and 'B' in B)
    h = Game(acts, [work(), work()])
    won, _ = h.solve(); assert won
    fixed = 0
    for lab in h.labels():
        assert h.legal(h.q0(), lab)
        tree = (0, {0: lab}, {(0, a): 0 for a in letters})
        assert not tree_is_sound(h, tree); fixed += 1
    two = (0, {0: ((full, 1), (full, 0)), 1: ((full, 0), (full, 1))},
           {(s, a): 1 - s for s in (0, 1) for a in letters})
    assert tree_is_sound(h, two)
    print(f"scheduling example: marked states, both alternating selectors, the singleton "
          f"selector and 7 membership claims confirmed; all {fixed} one-label selectors lose "
          f"and the one-bit selector wins")

# ----------------------------------------------------------------------------

def random_two_round(rng, acts):
    letters = list(itertools.product(*acts)); p = rng.choice([0.35, 0.5, 0.65, 0.8, 0.9])
    shared = rng.random() < 0.3
    w0 = {(a, b): rng.random() < p for a in letters for b in letters}
    w1 = w0 if shared else {(a, b): rng.random() < p for a in letters for b in letters}
    inst = []
    if rng.random() < 0.5:
        for i in range(2):
            if rng.random() < 0.6:
                inst.append((i, rng.choice(acts[i]), {y: rng.choice(acts[i]) for y in acts[1 - i]}))
    return [w0, w1], inst

def random_cyclic(rng):
    acts = [[0, 1], [0, 1]]; letters = list(itertools.product(*acts)); goals = []
    bias = rng.choice([0.3, 0.5, 0.7, 0.85]); shared = rng.random() < 0.35
    for i in range(2):
        if i == 1 and shared:
            goals.append(goals[0]); break
        m = rng.choice([1, 2, 2, 3]); ncol = rng.choice([1, 1, 2])
        delta = {(z, a): rng.randrange(m) for z in range(m) for a in letters}
        col = {(z, a): frozenset(c for c in range(ncol) if rng.random() < 0.4)
               for z in range(m) for a in letters}
        table = {B: rng.random() < bias for r in range(ncol + 1)
                 for B in map(frozenset, itertools.combinations(range(ncol), r))}
        goals.append((0, delta, col, lambda B, t=table: t[B]))
    machines = []
    for i in range(2):
        if rng.random() < 0.4:
            k = rng.choice([1, 2])
            out = {s: rng.choice(acts[i]) for s in range(k)}
            delta = {(s, a): rng.randrange(k) for s in range(k) for a in letters}
            machines.append((i, 0, out, delta))
    return Game(acts, goals, machines)

def main():
    seed = int(sys.argv[1]) if len(sys.argv) > 1 else 2027
    n_two = int(sys.argv[2]) if len(sys.argv) > 2 else 600
    n_cyc = int(sys.argv[3]) if len(sys.argv) > 3 else 150
    rng = random.Random(seed)
    scheduling()
    yes = no = ext = 0
    for k in range(n_two):
        acts = [[0, 1], [0, 1]] if k % 10 else [[0, 1], [0, 1, 2]]
        win, inst = random_two_round(rng, acts)
        expected = brute_force(acts, win, inst)
        got, _ = two_round_game(acts, win, inst).solve()
        assert got == expected, ("selector and brute force disagree", acts, win, inst)
        yes += expected; no += not expected; ext += bool(inst)
    print(f"two-round games: {n_two} compared with brute force "
          f"({yes} with an agreement, {no} without, {ext} with installed strategies)")
    n_three = int(sys.argv[4]) if len(sys.argv) > 4 else 200
    yes = 0
    for k in range(n_three):
        acts = [[0, 1], [0, 1], [0, 1]]; letters = list(itertools.product(*acts))
        p = rng.choice([0.5, 0.7, 0.85])
        win = [{a: rng.random() < p for a in letters} for _ in range(3)]
        expected = brute_force_one_round(acts, win)
        got, _ = one_round_game(acts, win).solve()
        assert got == expected, ("three agents: selector and brute force disagree", win)
        yes += expected
    print(f"three-agent one-round games: {n_three} compared with brute force "
          f"({yes} with an agreement)")
    yes = 0; sizes = []; inst = 0; members = rejected = 0
    for k in range(n_cyc):
        g = random_cyclic(rng)
        got, info = g.solve(); yes += got; sizes.append(len(info['nodes']))
        direct, _ = g.solve_direct(); inst += bool(g.machines)
        assert got == direct, "the colours e_i and Definition 22 give different winners"
        if got:
            tree = tree_from_strategy(g, info)
            assert tree_is_sound(g, tree)
            for agent in range(g.n):
                for _ in range(8):
                    cand = random_machine(rng, g, agent, rng.choice([1, 2, 3]))
                    r = monitor_rejects(g, tree, cand)
                    assert automaton_rejects(g, tree, cand) == r, "monitor and tests disagree"
                    members += 1; rejected += r
    print(f"cyclic games: {n_cyc} solved and certified, with the same winner under both "
          f"encodings of the branch condition ({yes} won by the selector, {inst} with "
          f"installed strategies, largest product {max(sizes)} vertices)")
    print(f"monitors: on the generated trees, the automaton of Definition 33 and the two "
          f"tests of Definition 24 agree on {members} finite-state strategies "
          f"({rejected} rejected)")

if __name__ == '__main__':
    main()
