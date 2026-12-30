(* Index of the machine-checked results outside Section 3, in the numbering
   of the paper.  Section 3 is indexed in Main.v.                           *)

From Coq Require Import List.
Require Import Core Tree Nec Outcome Basics Main Gadget Ltl Common Monitor Safety.

(* ---- Section 2 ---------------------------------------------------------- *)
(* Lemma 7 *)
Definition Lemma_7_antitone := F_antitone.
Definition Lemma_7_enforcing := enforcing_admitted.
Definition Lemma_7_maximal := agreement_maximal.
(* Proposition 10: common goal, agents enumerated by a list *)
Definition Proposition_10 := common_goal.

(* ---- Section 4 (statements without automata) ---------------------------- *)
(* Lemma 31, equivalence (6): Fin(e_i) iff E_i or T_i, for finite lists *)
Definition Lemma_31 := live_colour.
(* Objective (5) is the branch condition (3) *)
Definition Objective_5 := selector_objective.
(* Proposition 34: X_i = Enf_i(L_i) *)
Definition Proposition_34 := monitor.
(* the plays accepted by all monitors are the winning branches *)
Definition Monitors_jointly := monitors_joint.

(* ---- Section 5 ---------------------------------------------------------- *)
(* Lemma 36: Mealy realizability of theta iff Moore realizability of theta^+ *)
Definition Lemma_36 := Mealy_Moore_LTL.
Definition Lemma_36_any_task := Mealy_to_Moore.
(* Proposition 37: an agreement exists iff the task is Moore-realizable *)
Definition Proposition_37_reduction := Proposition_37.
(* Proposition 39 *)
Definition Proposition_39_existence := gadget_existence.
Definition Proposition_39_only_candidate := gadget_unique.
Definition Proposition_39_extension := gadget_extension.
Definition Proposition_39_installed_wins := installed_profile_wins.
Definition Proposition_39_row_cannot_enforce := row_cannot_enforce.
Definition Proposition_39_column_cannot_enforce := column_cannot_enforce.
Definition Proposition_39_no_secure_profile := no_secure_profile.

(* ---- Section 6 ---------------------------------------------------------- *)
(* Corollary 40 *)
Definition Corollary_40 := safety_goals.

Check Proposition_10.
Check Lemma_31.
Check Proposition_34.
Check Lemma_36.
Check Proposition_37_reduction.
Check Proposition_39_existence.
Check Proposition_39_extension.
Check Corollary_40.

Print Assumptions Proposition_10.
Print Assumptions Lemma_31.
Print Assumptions Proposition_34.
Print Assumptions Monitors_jointly.
Print Assumptions Lemma_36.
Print Assumptions Proposition_37_reduction.
Print Assumptions Proposition_39_existence.
Print Assumptions Proposition_39_only_candidate.
Print Assumptions Proposition_39_extension.
Print Assumptions Proposition_39_no_secure_profile.
Print Assumptions Corollary_40.
