(* Summary of the machine-checked results, in the numbering of the paper. *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality.
Require Import Core Tree Nec Outcome.

Section Main.

Variable I : Type.                         (* agents                       *)
Variable Act : I -> Type.                  (* actions                      *)
Variable G : I -> Play Act -> Prop.        (* goals: arbitrary sets of plays *)
Variable R : Fam Act.                      (* installed strategies         *)
Variable i0 : I.                           (* there is at least one agent  *)

Definition extends (X : Fam Act) : Prop := forall i (u : Strat Act i), R i u -> X i u.

(* Lemma 20 *)
Theorem Lemma_20 (X : Fam Act) (r : Play Act) :
  agreement G X -> retainedBranch X r ->
  ((forall i, supp X i r) /\ (forall i, G i r)) \/
  (exists i, ~ supp X i r /\ ~ G i r /\ forall j, j <> i -> supp X j r).
Proof. apply unique_responsibility. Qed.

(* every sound menu tree has an assignment *)
Lemma assignment_exists (T : Tree Act) :
  sound Act G R T -> exists c, assignment Act G R T c.
Proof.
  intros [_ [_ Hbc]].
  assert (H : forall r, exists i, branch Act T r -> ~ wins G r -> Bset Act G R T i r).
  { intros r. destruct (classic (branch Act T r /\ ~ wins G r)) as [[Hb Hl]|Hn].
    - assert (Hex : exists i, Bset Act G R T i r).
      { apply NNPP; intros Hno. apply Hl. apply Hbc; [exact Hb|]. intros i.
        destruct (classic (G i r)) as [HG|HG]; [left; exact HG|right].
        destruct (classic (Edef Act T i r)) as [HE|HE]; [left; exact HE|right].
        apply NNPP; intros HT. apply Hno. exists i. split; [exact HG|split; assumption]. }
      destruct Hex as [i Hi]. exists i; intros _ _; exact Hi.
    - exists i0. intros Hb Hl. exfalso; apply Hn; split; assumption. }
  destruct (choice _ H) as [c Hc]. exists c. exact Hc.
Qed.

(* Theorem 23 *)
Theorem Theorem_23 :
  (exists X : Fam Act, agreement G X /\ extends X) <->
  (exists T : Tree Act, sound Act G R T).
Proof.
  split.
  - intros [X [HX HR]]. exists (TX I Act G X HX). exact (necessity I Act G R X HX HR).
  - intros [T HT]. destruct (assignment_exists T HT) as [c Hc].
    exists (XT Act G T c). apply sufficiency; assumption.
Qed.

(* Theorem 23, sufficiency, with the induced sets made explicit *)
Theorem Theorem_23_construction (T : Tree Act) (c : Play Act -> I) :
  sound Act G R T -> assignment Act G R T c ->
  agreement G (XT Act G T c) /\ extends (XT Act G T c).
Proof. intros HT Hc. apply sufficiency; assumption. Qed.

(* Proposition 26 *)
Theorem Proposition_26 (X : Fam Act) :
  agreement G X -> extends X ->
  exists (T : Tree Act) (c : Play Act -> I),
    sound Act G R T /\ assignment Act G R T c /\
    forall i (u : Strat Act i), X i u <-> XT Act G T c i u.
Proof.
  intros HX HR. exists (TX I Act G X HX).
  destruct (recover I Act G R X HX HR i0) as [c [Hc Heq]].
  exists c. split; [exact (necessity I Act G R X HX HR)|split; assumption].
Qed.

(* Lemma 17 and the definition of F_i through profiles *)
Theorem Lemma_17 (l0 : Letter Act) (s : profile I Act) (r : Play Act) :
  (forall j, supports (s j) r) <-> r = out I Act l0 s.
Proof.
  split; [apply out_unique|]. intros -> j. apply out_supports.
Qed.

Theorem F_as_in_the_paper (l0 : Letter Act) (X : Fam Act) (i : I) (u : Strat Act i) :
  F G X u <-> Fprof I Act G l0 X i u.
Proof. apply F_profiles. Qed.

End Main.

Print Assumptions Lemma_20.
Print Assumptions Theorem_23.
Print Assumptions Theorem_23_construction.
Print Assumptions Proposition_26.
Print Assumptions Lemma_17.
Print Assumptions F_as_in_the_paper.
