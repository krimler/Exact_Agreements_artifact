# Machine-checked proofs (Coq 8.18)

`make` compiles everything in about ten seconds and prints, for each main
result, the axioms it depends on. No external libraries are needed and no
proof is admitted.

| Paper | Coq | File |
|---|---|---|
| Lemma 7 (antitone, enforcing strategies admitted, maximality) | `F_antitone`, `enforcing_admitted`, `agreement_maximal` | `Basics.v` |
| Proposition 10 (common goal) | `common_goal` | `Common.v` |
| Lemma 17 (outcomes and support) | `Lemma_17` | `Outcome.v`, `Main.v` |
| Lemma 19 (retained children) | `retained_iff` | `Nec.v` |
| Lemma 20 (one responsible agent) | `Lemma_20` | `Core.v`, `Main.v` |
| Theorem 23 (menu trees) | `Theorem_23` | `Main.v` |
| Theorem 23, necessity | `necessity` | `Nec.v` |
| Theorem 23, sufficiency, and Lemma 25 | `sufficiency`, `lists_admitted`, `realize`, `branch_support_iff` | `Tree.v` |
| Proposition 26 (every agreement is induced) | `Proposition_26` | `Main.v` |
| Lemma 31, `Fin(e_i)` iff `E_i` or `T_i` | `live_colour` | `Monitor.v` |
| Objective (5) is condition (3) | `selector_objective` | `Monitor.v` |
| Proposition 34 (monitors) | `monitor` | `Monitor.v` |
| Plays accepted by all monitors are the winning branches | `monitors_joint` | `Monitor.v` |
| Lemma 36 (Mealy to Moore), for LTL and for arbitrary tasks | `Mealy_Moore_LTL`, `Mealy_to_Moore` | `Ltl.v`, `Gadget.v` |
| Proposition 37 (one real goal) | `Proposition_37`, `one_real_goal` | `Gadget.v`, `Basics.v` |
| Proposition 39 (gadget): existence, the only candidate, extension | `gadget_existence`, `gadget_unique`, `gadget_extension` | `Gadget.v` |
| Proposition 39, restrictions (2) and (3), installed profile wins | `row_cannot_enforce`, `column_cannot_enforce`, `no_secure_profile`, `installed_profile_wins` | `Gadget.v` |
| Corollary 40 (safety goals) | `safety_goals` | `Safety.v` |

`Main.v` and `Summary.v` list these results under the paper's numbers.

## What is and is not covered

Covered: Lemma 7 and Proposition 10; all of Section 3; from Section 4 the
statements that do not involve automata; all of Section 5 except the cited
hardness of LTL realizability; Corollary 40.

Not covered:

- Section 4: the goal automata and the computation of `W_i` (Lemma 27), the
  finite selector game and its finite-memory strategies (Proposition 32),
  the monitor automata as finite objects, Corollary 35 and the complexity
  analysis. The script `sanity/selector_check.py` tests these on small games.
- The cited results: 2EXPTIME-hardness of LTL realizability with Mealy timing
  and the solution of Emerson-Lei games.
- Proposition 41 and the examples.

## How the formal statements relate to the paper

- **Goals** are arbitrary sets of plays, so LTL goals are a special case.
- **Lists** are arbitrary sets of strategies in Section 3. `Monitor.v` uses
  finite lists, which Lemma 31 needs. There an installed strategy counts as
  live after a history if it supports the history; in the paper this is
  Lemma 29, which is about the entries of the finite machines.
- **Histories** are pairs `(t, p)`: the first `t` letters of the play `p`.
  A **strategy** is a function of such pairs that depends only on the first
  `t` letters (`causal`). This is the same as a function on finite histories.
- **`F G X u`** says that `u` achieves its goal on every play supported by
  `u` and by some admitted strategy of every peer. `F_as_in_the_paper` proves
  that this is the paper's definition through profiles and outcomes.
- **`W i n r`** says that some strategy of `i` achieves the goal on every
  play that extends the history `(n, r)` and follows the strategy from round
  `n` on. This is the paper's `W_i` with continuation strategies replaced by
  the plays they produce.
- **Menu trees** label every pair `(n, p)`, causally, with menus and
  defaults. `retained T n r` says that the history `(n, r)` is retained.
- An **assignment** is a total function on plays; only its values on losing
  branches are used. Proposition 34 holds for every assignment, not only for
  the least-index one.
- **Monitors** are given by the set `L i` of plays they accept: a play is
  rejected if it leaves the tree with an omitted action of agent `i`, or if
  it is a losing branch assigned to `i`. That a finite automaton recognizes
  this set is not formalized.
- **Realizability.** A Moore system is a function of the inputs before the
  current round, a Mealy system also reads the current input. A task is an
  arbitrary set of input/output sequences. `Ltl.v` defines LTL with next and
  until over input and output signals and proves that replacing every output
  signal `o` by `X o` shifts the outputs by one round.
- **The gadget** of Proposition 39 uses the tags `A0, A1, B, C` and
  `L, R, Z1, Z2` (two codes are read as `Z`) and arbitrary nonempty data
  types. The goals are the formulas of the paper with `phi` replaced by an
  arbitrary task on the data from round one onward.
- `Theorem_23`, `Proposition_26` and `Corollary_40` assume that there is at
  least one agent. `common_goal` assumes a list that contains every agent.

## Axioms

Classical logic, functional extensionality, indefinite description (a form
of the axiom of choice) and, for necessity, Proposition 26 and Corollary 40,
propositional extensionality. All are standard and mutually consistent.
Lemma 36 for LTL uses no axiom.
