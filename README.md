# Exact Strategy Agreements in Concurrent LTL Games: proofs and tests

Supplementary material for the paper. It contains the
machine-checked proofs and the test program that Section 7 of the paper
describes. Statement numbers below are those of the paper.

## Contents

- `formal/`: a Coq development (about 2,000 lines, no external libraries, no
  admitted proofs). `formal/README.md` maps each result of the paper to its
  Coq theorem and says precisely what is and is not covered.
- `sanity/selector_check.py`: an implementation of the selector game of
  Section 4 for goals given by explicit automata, with its tests.
- `sanity/normal_form.py`, `sanity/gadget.py`: two small enumeration checks
  for Section 2 and for the table of Proposition 39.

## Requirements

- Coq 8.18 (the version used) and GNU Make for the proofs.
- Python 3 with assertions enabled for the tests. Only the standard library
  is used.

## Running

    make proofs      # about ten seconds; prints the axioms behind each result
    make tests       # about four minutes
    make quick       # a one-minute subset of the selector tests

`make tests` should end with the five lines stored in
`sanity/expected-selector-check.txt`.

## What is established

Machine-checked in Coq, with goals as arbitrary sets of plays:

- Section 2: Lemma 7, Proposition 10.
- Section 3: Lemma 20, both directions of Theorem 23 with Lemma 25,
  Proposition 26.
- Section 4: Lemma 31, and Proposition 34 for arbitrary menu trees and
  assignments.
- Sections 5 and 6: the reductions in Lemma 36 and Propositions 37 and 39,
  and the equivalence in Corollary 40.

The proofs use classical logic, functional and propositional extensionality
and indefinite description. `make proofs` lists them per result.

Tested, not proved: the automata constructions of Section 4. The script

- compares the selector game with an enumeration of all solutions of
  equation (1) on 600 two-agent games decided by two rounds and 200
  three-agent games decided by one round;
- on 150 two-agent games with cyclic goal automata, checks the winner's
  strategy against objective (5) without using the parity translation,
  checks every generated tree against Definition 22, and solves the game a
  second time with a different encoding of condition (3);
- compares the monitors of Definition 33 with the two tests of Definition 24
  on 1,136 random finite-state strategies;
- confirms the claims of the example in Section 4.5.

Not covered: the cited results (hardness of LTL realizability, the solution
of Emerson-Lei games), the running time analysis, and Proposition 41.
