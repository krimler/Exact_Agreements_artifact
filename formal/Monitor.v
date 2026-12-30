(* Section 4, the statements that do not depend on automata.
   - Lemma 31: with finite lists, the colour e_i occurs finitely often
     exactly when agent i eventually follows its defaults or one installed
     strategy supports the branch.  Hence the selector's objective is the
     branch condition of a sound menu tree.
   - Proposition 34: X_i(T,c) is the set of strategies all of whose plays
     are accepted by the monitor of agent i.
   - The plays accepted by all monitors are the winning branches.           *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality List.
Require Import Core Tree Outcome Basics.

Section Extend.
Variable I : Type.
Variable Act : I -> Type.
Local Notation play := (Play Act).
Local Notation strat := (Strat Act).

(* the outcome of a profile follows every history that all its strategies support *)
Lemma out_follows (l0 : Letter Act) (s : profile I Act) n (r : play) :
  (forall j, supportsTo (s j) n r) -> agree n (out I Act l0 s) r.
Proof.
  intros H. induction n as [|n IH]; intros k Hk; [lia|].
  assert (Hn : agree n (out I Act l0 s) r).
  { apply IH. intros j t Ht. apply (H j). lia. }
  destruct (Nat.eq_dec k n) as [->|Hne]; [|apply Hn; lia].
  extensionality j. rewrite out_step. rewrite (causal (s j) Hn). apply H; lia.
Qed.

(* every history that u supports extends to a play that u supports:
   the peers keep playing their part of r                                 *)
Lemma extend_play i (u : strat i) n (r : play) :
  supportsTo u n r -> exists r', agree n r' r /\ supports u r'.
Proof.
  intros Hu.
  pose (P := fun j : I => match excluded_middle_informative (j = i) with
                          | left e => eq_rect_r (fun k => strat k) u e
                          | right _ => openloop I Act j r end).
  assert (HPi : P i = u).
  { unfold P. destruct (excluded_middle_informative (i = i)) as [e|ne];
      [|exfalso; apply ne; reflexivity].
    rewrite (proof_irrelevance _ e eq_refl). reflexivity. }
  exists (out I Act (r 0) P). split.
  - apply out_follows. intros j. destruct (classic (j = i)) as [E|E].
    + subst j. rewrite HPi. exact Hu.
    + unfold P. destruct (excluded_middle_informative (j = i)) as [e|ne]; [contradiction|].
      intros t _. reflexivity.
  - assert (H := out_supports I Act (r 0) P i). rewrite HPi in H. exact H.
Qed.
End Extend.

Section Monitor.
Variable I : Type.
Variable Act : I -> Type.
Variable G : I -> Play Act -> Prop.
Variable Rl : forall i, list (Strat Act i).      (* the lists are finite *)
Definition Rf : Fam Act := fun i u => In u (Rl i).
Variable T : Tree Act.
Variable c : Play Act -> I.

Local Notation play := (Play Act).
Local Notation strat := (Strat Act).

(* ---------------- Lemma 31 --------------------------------------------- *)

(* some installed strategy of i supports the history up to and including round n *)
Definition live (i : I) (n : nat) (r : play) : Prop :=
  exists u, In u (Rl i) /\ supportsTo u (S n) r.
(* the colour e_i is emitted in round n *)
Definition ecol (i : I) (n : nat) (r : play) : Prop :=
  r n i <> dflt T i n r /\ ~ live i n r.
Definition FinE (i : I) (r : play) : Prop := exists t0, forall t, t0 <= t -> ~ ecol i t r.

Lemma dead_bound i (l : list (strat i)) (r : play) :
  (forall u, In u l -> ~ supports u r) ->
  exists N, forall u, In u l -> exists t, t < N /\ u t r <> r t i.
Proof.
  induction l as [|u l IH]; intros H.
  - exists 0. intros u [].
  - destruct IH as [N HN]; [intros v Hv; apply H; right; exact Hv|].
    destruct (not_all_ex_not _ _ (H u (or_introl eq_refl))) as [t Ht].
    exists (max N (S t)). intros v [E|Hv].
    + subst v. exists t. split; [lia|exact Ht].
    + destruct (HN v Hv) as [k [Hk Hd]]. exists k. split; [lia|exact Hd].
Qed.

Theorem live_colour i r : FinE i r <-> (Edef Act T i r \/ Tinst Act Rf i r).
Proof.
  split.
  - intros [t0 H]. destruct (classic (Tinst Act Rf i r)) as [HT|HT]; [right; exact HT|left].
    destruct (dead_bound i (Rl i) r) as [N HN].
    { intros u Hu Hs. apply HT. exists u. split; assumption. }
    exists (max t0 N). intros t Ht. apply NNPP; intros Hne. apply (H t); [lia|].
    split; [exact Hne|].
    intros [u [Hu Hs]]. destruct (HN u Hu) as [k [Hk Hd]]. apply Hd. apply Hs. lia.
  - intros [[t0 H]|[u [Hu Hs]]].
    + exists t0. intros t Ht [Hne _]. apply Hne. apply H; exact Ht.
    + exists 0. intros t _ [_ Hl]. apply Hl. exists u. split; [exact Hu|].
      intros k _. apply Hs.
Qed.

(* the selector's objective (5) is the branch condition (3) *)
Theorem selector_objective :
  BranchCond I Act G Rf T <->
  (forall r, branch Act T r -> (forall i, G i r \/ FinE i r) -> wins G r).
Proof.
  split; intros H r Hb Hall; apply (H r Hb); intros i; destruct (Hall i) as [HG|HE].
  - left; exact HG.
  - right. apply (proj1 (live_colour i r)). exact HE.
  - left; exact HG.
  - right. apply (proj2 (live_colour i r)). exact HE.
Qed.

(* ---------------- monitors --------------------------------------------- *)

(* the play leaves the tree, and at that moment i's own action is omitted *)
Definition rejectExit (i : I) (r : play) : Prop :=
  exists n, retained Act T n r /\ ~ menu T i n r (r n i).
(* the play stays in the tree, loses, and is assigned to i *)
Definition rejectBranch (i : I) (r : play) : Prop :=
  branch Act T r /\ ~ wins G r /\ c r = i.
(* the plays accepted by the monitor of agent i *)
Definition L (i : I) (r : play) : Prop := ~ rejectExit i r /\ ~ rejectBranch i r.

(* Proposition 34 *)
Theorem monitor i (u : strat i) :
  XT Act G T c i u <-> (forall r, supports u r -> L i r).
Proof.
  split.
  - intros [Hm Hb] r Hs. split.
    + intros [n [Hr Hno]]. apply Hno. rewrite <- (Hs n).
      apply Hm; [exact Hr|apply supports_To; exact Hs].
    + intros [Hbr [Hl Hc]]. exact (Hb r Hbr Hs Hl Hc).
  - intros H. split.
    + intros n r Hr Hs. destruct (extend_play I Act i u n r Hs) as [r' [Ha Hs']].
      destruct (H r' Hs') as [Hex _].
      apply NNPP; intros Hno. apply Hex. exists n. split.
      * apply (retained_agree I Act T n r r'); [apply agree_sym; exact Ha|exact Hr].
      * intros Hm. apply Hno. rewrite <- (Hs' n) in Hm. rewrite (causal u Ha) in Hm.
        exact (menu_causal I Act T i n r' r _ Ha Hm).
    + intros r Hbr Hs Hl Hc. destruct (H r Hs) as [_ Hrb]. apply Hrb.
      split; [exact Hbr|split; assumption].
Qed.

(* the plays accepted by all monitors are the winning branches *)
Theorem monitors_joint r : (forall i, L i r) <-> (branch Act T r /\ wins G r).
Proof.
  split.
  - intros H.
    assert (Hret : forall n, retained Act T n r).
    { induction n as [|n IH]; [intros k Hk; lia|].
      apply retained_S; [exact IH|]. intros i. apply NNPP; intros Hno.
      apply (proj1 (H i)). exists n. split; assumption. }
    assert (Hb : branch Act T r) by (apply retained_branch; exact Hret).
    split; [exact Hb|]. apply NNPP; intros Hl.
    apply (proj2 (H (c r))). split; [exact Hb|split; [exact Hl|reflexivity]].
  - intros [Hb Hw] i. split.
    + intros [n [_ Hno]]. apply Hno. apply Hb.
    + intros [_ [Hl _]]. exact (Hl Hw).
Qed.

End Monitor.
