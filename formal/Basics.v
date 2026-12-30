(* Lemma 7 of the paper, and the set-theoretic core of Proposition 37:
   if all agents except one have a goal that is always true, an agreement
   exists exactly when the remaining agent can enforce its goal.           *)

From Coq Require Import Arith Lia Classical FunctionalExtensionality.
Require Import Core.

Section Basics.

Variable I : Type.
Variable Act : I -> Type.
Variable G : I -> Play Act -> Prop.

Local Notation play := (Play Act).
Local Notation strat := (Strat Act).

(* strategies that enforce the goal against unrestricted peers *)
Definition Enf (i : I) (u : strat i) : Prop := forall r, supports u r -> G i r.

Definition compatible (X : Fam Act) : Prop := forall i (u : strat i), X i u -> F G X u.

(* Lemma 7(1) *)
Lemma F_antitone (X Y : Fam Act) i (u : strat i) :
  (forall j, j <> i -> forall v : strat j, X j v -> Y j v) -> F G Y u -> F G X u.
Proof.
  intros Hsub HF r Hs Hp. apply HF; [exact Hs|]. intros j Hj.
  destruct (Hp j Hj) as [v [Hv Hsv]]. exists v; split; [apply Hsub; assumption|exact Hsv].
Qed.

(* Lemma 7(2) *)
Lemma enforcing_admitted (X : Fam Act) i (u : strat i) : agreement G X -> Enf i u -> X i u.
Proof. intros HX He. apply (proj2 (HX i)). intros r Hs _. apply He; exact Hs. Qed.

(* Lemma 7(3) *)
Lemma agreement_maximal (X Y : Fam Act) :
  agreement G X -> compatible Y -> (forall i (u : strat i), X i u -> Y i u) ->
  forall i (u : strat i), Y i u -> X i u.
Proof.
  intros HX HY Hsub i u Hu. apply (proj2 (HX i)).
  apply F_antitone with Y; [intros j _ v; apply Hsub|apply HY; exact Hu].
Qed.

(* the open-loop strategy that plays agent j's part of r *)
Definition openloop (j : I) (r : play) : strat j :=
  @mkStrat I Act j (fun t _ => r t j) (fun t p q _ => eq_refl).
Lemma openloop_supports j r : supports (openloop j r) r.
Proof. intros t; reflexivity. Qed.

(* Proposition 37, without the reduction from LTL realizability *)
Theorem one_real_goal (i : I) :
  (forall j, j <> i -> forall r, G j r) ->
  ((exists X, agreement G X) <-> (exists u : strat i, Enf i u)).
Proof.
  intros Htop. split.
  - intros [X HX]. destruct (HX i) as [[u Hu] Hiff]. exists u. intros r Hs.
    apply (proj1 (Hiff u) Hu r Hs). intros j Hj. exists (openloop j r). split.
    + apply (proj2 (HX j)). intros p _ _. apply Htop; exact Hj.
    + apply openloop_supports.
  - intros [u Hu]. exists (fun j v => Enf j v). intros j. split.
    + destruct (classic (j = i)) as [->|Hne]; [exists u; exact Hu|].
      destruct (classic (inhabited play)) as [[r]|Hno].
      * exists (openloop j r). intros p _. apply Htop; exact Hne.
      * exists (@mkStrat I Act j (fun t p => False_rect _ (Hno (inhabits p)))
                 (fun t p q _ => False_ind _ (Hno (inhabits p)))).
        intros p _. apply Htop; exact Hne.
    + intros v; split.
      * intros Hv r Hs _. apply Hv; exact Hs.
      * intros HF r Hs. destruct (classic (j = i)) as [->|Hne]; [|apply Htop; exact Hne].
        apply HF; [exact Hs|]. intros k Hk. exists (openloop k r). split.
        -- intros p _. apply Htop; exact Hk.
        -- apply openloop_supports.
Qed.

End Basics.
