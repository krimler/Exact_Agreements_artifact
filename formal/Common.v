(* Proposition 10: with a common goal, every compatible tuple of nonempty
   sets is contained in an agreement.  The agents are visited once, in the
   order of a list that contains all of them.                               *)

From Coq Require Import Arith Lia Classical List.
Require Import Core Basics.

Section Common.
Variable I : Type.
Variable Act : I -> Type.
Variable G0 : Play Act -> Prop.               (* the common goal *)
Definition Gc : I -> Play Act -> Prop := fun _ => G0.

Local Notation strat := (Strat Act).
Local Notation compat := (compatible I Act Gc).

(* replace the set of agent i by F_i *)
Definition upd (Y : Fam Act) (i : I) : Fam Act :=
  fun j v => (j = i -> F Gc Y v) /\ (j <> i -> Y j v).

Definition exactAt (Y : Fam Act) (j : I) : Prop := forall v : strat j, Y j v <-> F Gc Y v.

Lemma upd_grow Y i : compat Y -> forall j (v : strat j), Y j v -> upd Y i j v.
Proof. intros HY j v Hv. split; intros _; [apply HY; exact Hv|exact Hv]. Qed.

Lemma upd_other Y i j (v : strat j) : j <> i -> upd Y i j v -> Y j v.
Proof. intros Hne [_ H]. exact (H Hne). Qed.

Lemma upd_compat Y i : compat Y -> compat (upd Y i).
Proof.
  intros HY j v [Hi Hne] r Hs Hp.
  destruct (classic (j = i)) as [E|E].
  - apply (Hi E r Hs). intros k Hk. destruct (Hp k Hk) as [w [Hw Hsw]].
    exists w. split; [|exact Hsw]. apply (upd_other Y i); [|exact Hw].
    intros Hki. apply Hk. rewrite Hki. symmetry. exact E.
  - destruct (Hp i (fun H => E (eq_sym H))) as [w [[Hw _] Hsw]].
    change (Gc i r). apply (Hw eq_refl r Hsw). intros k Hk.
    destruct (classic (k = j)) as [Ekj|Ekj].
    + subst k. exists v. split; [exact (Hne E)|exact Hs].
    + destruct (Hp k Ekj) as [w' [Hw' Hsw']]. exists w'. split; [|exact Hsw'].
      exact (upd_other Y i k w' Hk Hw').
Qed.

Lemma upd_exact_self Y i : exactAt (upd Y i) i.
Proof.
  intros v. split.
  - intros [H _]. apply (F_antitone I Act Gc (upd Y i) Y i v); [|exact (H eq_refl)].
    intros j Hj w Hw. exact (upd_other Y i j w Hj Hw).
  - intros H. split; [intros _|intros Hne; exfalso; apply Hne; reflexivity].
    apply (F_antitone I Act Gc Y (upd Y i) i v); [|exact H].
    intros j Hj w Hw. split; [intros E; exfalso; exact (Hj E)|intros _; exact Hw].
Qed.

Lemma upd_exact_keep Y i j : compat Y -> exactAt Y j -> exactAt (upd Y i) j.
Proof.
  intros HY Hj. destruct (classic (j = i)) as [E|E]; [subst j; apply upd_exact_self|].
  intros v. split.
  - intros Hv. apply (upd_compat Y i HY). exact Hv.
  - intros H. apply (upd_grow Y i HY). apply (proj2 (Hj v)).
    apply (F_antitone I Act Gc Y (upd Y i) j v); [|exact H].
    intros k _ w Hw. apply (upd_grow Y i HY). exact Hw.
Qed.

Fixpoint iter (l : list I) (Y : Fam Act) : Fam Act :=
  match l with nil => Y | i :: l' => iter l' (upd Y i) end.

Lemma iter_spec l : forall Y, compat Y ->
  compat (iter l Y) /\ (forall j (v : strat j), Y j v -> iter l Y j v) /\
  (forall j, exactAt Y j -> exactAt (iter l Y) j) /\
  (forall j, In j l -> exactAt (iter l Y) j).
Proof.
  induction l as [|i l IH]; intros Y HY.
  - split; [exact HY|]. split; [intros j v H; exact H|]. split; [intros j H; exact H|intros j []].
  - destruct (IH (upd Y i) (upd_compat Y i HY)) as [H1 [H2 [H3 H4]]].
    split; [exact H1|]. split; [intros j v Hv; apply H2; apply (upd_grow Y i HY); exact Hv|].
    split; [intros j Hj; apply H3; apply (upd_exact_keep Y i j HY Hj)|].
    intros j [E|Hin]; [subst j; apply H3; apply upd_exact_self|apply H4; exact Hin].
Qed.

(* Proposition 10 *)
Theorem common_goal (l : list I) (Y : Fam Act) :
  (forall i, In i l) -> compat Y -> (forall i, exists u, Y i u) ->
  exists X, agreement Gc X /\ forall i (u : strat i), Y i u -> X i u.
Proof.
  intros Hl HY Hne. destruct (iter_spec l Y HY) as [_ [H2 [_ H4]]].
  exists (iter l Y). split; [|exact H2].
  intros i. split; [destruct (Hne i) as [u Hu]; exists u; apply H2; exact Hu|].
  exact (H4 i (Hl i)).
Qed.

End Common.
