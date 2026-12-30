(* Corollary 40: for safety goals, an agreement extending the lists exists
   exactly when some menu tree satisfies retention and exclusion and retains
   no bad prefix.                                                            *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality.
Require Import Core Tree Nec Outcome Basics Main Monitor.

Section Safety.
Variable I : Type.
Variable Act : I -> Type.
Variable G : I -> Play Act -> Prop.
Variable R : Fam Act.
Variable i0 : I.

Local Notation play := (Play Act).

(* the history (n, r) is a bad prefix for the goal of agent i *)
Definition bad (i : I) (n : nat) (r : play) : Prop := forall p, agree n p r -> ~ G i p.
(* every violating play has a bad prefix *)
Definition safety : Prop := forall i r, ~ G i r -> exists n, bad i n r.
Definition NoBad (T : Tree Act) : Prop :=
  forall n r, retained Act T n r -> forall i, ~ bad i n r.

Theorem safety_goals : safety ->
  ((exists X : Fam Act, agreement G X /\ extends I Act R X) <->
   (exists T : Tree Act, Retention I Act R T /\ Exclusion I Act G T /\ NoBad T)).
Proof.
  intros Hsafe. split.
  - intros [X [HX HR]]. exists (TX I Act G X HX).
    destruct (necessity I Act G R X HX HR) as [Hret [Hexc _]].
    split; [exact Hret|]. split; [exact Hexc|].
    intros n r Hr i Hbad.
    assert (Hto : forall j, suppTo X j n r) by exact (proj1 (retained_iff I Act G X HX n r) Hr).
    pose (P := fun j => proj1_sig (constructive_indefinite_description _ (Hto j))).
    assert (HP : forall j, X j (P j) /\ supportsTo (P j) n r)
      by (intros j; exact (proj2_sig (constructive_indefinite_description _ (Hto j)))).
    apply (Hbad (out I Act (r 0) P)).
    + apply out_follows. intros j. exact (proj2 (HP j)).
    + apply (proj1 (proj2 (HX i) (P i)) (proj1 (HP i)) _ (out_supports I Act (r 0) P i)).
      intros j _. exists (P j). split; [exact (proj1 (HP j))|apply out_supports].
  - intros [T [Hret [Hexc Hnb]]]. apply (proj2 (Theorem_23 I Act G R i0)).
    exists T. split; [exact Hret|]. split; [exact Hexc|].
    intros r Hb _ i. apply NNPP; intros HG.
    destruct (Hsafe i r HG) as [n Hbad].
    exact (Hnb n r (branch_retained I Act T n r Hb) i Hbad).
Qed.

End Safety.
