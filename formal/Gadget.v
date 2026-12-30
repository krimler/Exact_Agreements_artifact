(* Section 5 of the paper.
   - Lemma 36, semantically: shifting outputs by one round turns Mealy
     realizability into Moore realizability.
   - Proposition 37: with one real goal, an agreement exists exactly when the
     task is Moore-realizable.
   - Proposition 39: the tag gadget, with its three restrictions and the
     extension claim.
   Tasks are arbitrary properties of data sequences, so LTL tasks are covered. *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality Bool.
Require Import Core Outcome Basics.

Section Realizability.
Variable In Out : Type.

(* a Moore system reads the inputs before round t, a Mealy system also u t *)
Record Moore : Type := mkMoore {
  mo :> nat -> (nat -> In) -> Out;
  mo_causal : forall t u u', (forall k, k < t -> u k = u' k) -> mo t u = mo t u' }.
Record Mealy : Type := mkMealy {
  me :> nat -> (nat -> In) -> Out;
  me_causal : forall t u u', (forall k, k <= t -> u k = u' k) -> me t u = me t u' }.

Definition realizes (task : (nat -> In * Out) -> Prop) (f : nat -> (nat -> In) -> Out) : Prop :=
  forall u : nat -> In, task (fun t => (u t, f t u)).

(* the task obtained by reading every output one round later *)
Definition shift (task : (nat -> In * Out) -> Prop) : (nat -> In * Out) -> Prop :=
  fun d => task (fun t => (fst (d t), snd (d (S t)))).

(* Lemma 36, semantic part *)
Theorem Mealy_to_Moore (out0 : Out) (task : (nat -> In * Out) -> Prop) :
  (exists g : Mealy, realizes task g) <-> (exists f : Moore, realizes (shift task) f).
Proof.
  split.
  - intros [g Hg].
    assert (Hc : forall t u u', (forall k, k < t -> u k = u' k) ->
              match t with 0 => out0 | S k => g k u end = match t with 0 => out0 | S k => g k u' end).
    { intros [|k] u u' H; [reflexivity|]. apply me_causal. intros j Hj; apply H; lia. }
    exists (mkMoore (fun t u => match t with 0 => out0 | S k => g k u end) Hc).
    intros u. unfold shift. simpl. apply Hg.
  - intros [f Hf].
    assert (Hc : forall t u u', (forall k, k <= t -> u k = u' k) -> f (S t) u = f (S t) u').
    { intros t u u' H. apply mo_causal. intros j Hj; apply H; lia. }
    exists (mkMealy (fun t u => f (S t) u) Hc).
    intros u. exact (Hf u).
Qed.
End Realizability.
Arguments realizes [In Out] task f.
Arguments shift [In Out] task _.
Arguments mkMoore [In Out] mo mo_causal.
Arguments mkMealy [In Out] me me_causal.
Arguments mo_causal [In Out] m t u u' _.
Arguments me_causal [In Out] m t u u' _.

(* two profiles that agree on histories shorter than n have outcomes that
   agree on the first n letters                                             *)
Lemma out_agree (I : Type) (Act : I -> Type) (l0 : Letter Act) (P P' : profile I Act) (n : nat) :
  (forall j t p, t < n -> P j t p = P' j t p) -> agree n (out I Act l0 P) (out I Act l0 P').
Proof.
  intros H. induction n as [|n IH]; intros k Hk; [lia|].
  assert (Hn : agree n (out I Act l0 P) (out I Act l0 P')) by (apply IH; intros j t p Ht; apply H; lia).
  destruct (Nat.eq_dec k n) as [->|Hne]; [|apply Hn; lia].
  extensionality j. rewrite !out_step. rewrite (H j n _ (Nat.lt_succ_diag_r n)).
  apply causal; exact Hn.
Qed.

(* ---------------------------------------------------------------------- *)
Section OneGoal.          (* Proposition 37 *)
Variable In Out : Type.
Variable in0 : In.
Variable out0 : Out.
Variable task : (nat -> In * Out) -> Prop.

(* agent true controls the outputs, agent false the inputs *)
Definition SAct (b : bool) : Type := if b then Out else In.
Definition SG (b : bool) (p : Play SAct) : Prop :=
  if b then task (fun t => ((p t false : In), (p t true : Out))) else True.

Definition sl0 : Letter SAct :=
  fun b => match b as b0 return SAct b0 with true => out0 | false => in0 end.
Definition spair (u : Strat SAct true) (v : Strat SAct false) : profile bool SAct :=
  fun b => match b as b0 return Strat SAct b0 with true => u | false => v end.
Definition sopen (w : nat -> In) : Strat SAct false :=
  @mkStrat bool SAct false (fun t _ => w t) (fun t p q _ => eq_refl).

Lemma SG_top : forall j, j <> true -> forall r : Play SAct, SG j r.
Proof. intros j Hj r. destruct j; [contradiction|exact Logic.I]. Qed.

Theorem Proposition_37 :
  (exists X, agreement SG X) <-> (exists f : Moore In Out, realizes task f).
Proof.
  split.
  - intros HX. apply (proj1 (one_real_goal bool SAct SG true SG_top)) in HX.
    destruct HX as [u Hu].
    pose (rw := fun w : nat -> In => out bool SAct sl0 (spair u (sopen w))).
    assert (Hc : forall t w w', (forall k, k < t -> w k = w' k) ->
              (u t (rw w) : Out) = (u t (rw w') : Out)).
    { intros t w w' H. apply (@causal bool SAct true u). unfold rw. apply out_agree.
      intros j k p Hk. destruct j; simpl; [reflexivity|apply H; exact Hk]. }
    exists (mkMoore (fun t w => (u t (rw w) : Out)) Hc).
    intros w.
    assert (Heq : (fun t => (w t, (u t (rw w) : Out)))
                = (fun t => ((rw w t false : In), (rw w t true : Out)))).
    { extensionality t. f_equal.
      - exact (out_supports bool SAct sl0 (spair u (sopen w)) false t).
      - exact (out_supports bool SAct sl0 (spair u (sopen w)) true t). }
    change (task (fun t => (w t, (u t (rw w) : Out)))). rewrite Heq.
    exact (Hu (rw w) (out_supports bool SAct sl0 (spair u (sopen w)) true)).
  - intros [f Hf]. apply (proj2 (one_real_goal bool SAct SG true SG_top)).
    assert (Hc : forall t (p q : Play SAct), agree t p q ->
              (f t (fun k => (p k false : In)) : SAct true) = f t (fun k => (q k false : In))).
    { intros t p q Ha. apply mo_causal. intros k Hk. rewrite (Ha k Hk). reflexivity. }
    exists (@mkStrat bool SAct true (fun t p => f t (fun k => (p k false : In))) Hc).
    intros r Hs.
    assert (Heq : (fun t => ((r t false : In), (r t true : Out)))
                = (fun t => ((fun k => (r k false : In)) t, f t (fun k => (r k false : In))))).
    { extensionality t. f_equal. symmetry. exact (Hs t). }
    change (task (fun t => ((r t false : In), (r t true : Out)))). rewrite Heq. apply Hf.
Qed.
End OneGoal.

(* ---------------------------------------------------------------------- *)
Section Gadget.           (* Proposition 39 *)
Variable In Out : Type.
Variable in0 : In.
Variable out0 : Out.
Variable task : (nat -> In * Out) -> Prop.

Inductive RTag : Type := A0 | A1 | TB | TC.
Inductive CTag : Type := TL | TR | Z1 | Z2.      (* two codes are read as Z *)

(* Row is agent true, Column is agent false *)
Definition GAct (b : bool) : Type := if b then (RTag * Out)%type else (CTag * In)%type.
Local Notation play := (Play GAct).
Local Notation strat := (Strat GAct).

Definition rtag (p : play) (t : nat) : RTag := fst (p t true : RTag * Out).
Definition rout (p : play) (t : nat) : Out := snd (p t true : RTag * Out).
Definition ctag (p : play) (t : nat) : CTag := fst (p t false : CTag * In).
Definition cin (p : play) (t : nat) : In := snd (p t false : CTag * In).

Definition isLR (c : CTag) : Prop := c = TL \/ c = TR.
(* the data from round one onward satisfy the task *)
Definition Phi (p : play) : Prop := task (fun t => (cin p (S t), rout p (S t))).

Definition GG (b : bool) (p : play) : Prop :=
  if b then (rtag p 0 = TB /\ ctag p 0 = TL) \/ (rtag p 0 = TC /\ ctag p 0 = TR) \/
            (isLR (ctag p 0) /\ (rtag p 0 = A0 \/ (rtag p 0 = A1 /\ Phi p)))
  else rtag p 0 = A0 \/ (rtag p 0 = A1 /\ isLR (ctag p 0)).

Definition gl0 : Letter GAct :=
  fun b => match b as b0 return GAct b0 with true => (A0, out0) | false => (TL, in0) end.
Definition p0 : play := fun _ => gl0.
Definition gpair (u : strat true) (v : strat false) : profile bool GAct :=
  fun b => match b as b0 return Strat GAct b0 with true => u | false => v end.
Definition playOf (u : strat true) (v : strat false) : play := out bool GAct gl0 (gpair u v).

Lemma playOf_row u v : supports u (playOf u v).
Proof. exact (out_supports bool GAct gl0 (gpair u v) true). Qed.
Lemma playOf_col u v : supports v (playOf u v).
Proof. exact (out_supports bool GAct gl0 (gpair u v) false). Qed.

Definition constS (b : bool) (a : GAct b) : strat b :=
  @mkStrat bool GAct b (fun _ _ => a) (fun t p q _ => eq_refl).

(* opening tags of strategies *)
Definition ropen (u : strat true) : RTag := fst (u 0 p0 : RTag * Out).
Definition copen (v : strat false) : CTag := fst (v 0 p0 : CTag * In).

Lemma rtag_open (u : strat true) r : supports u r -> rtag r 0 = ropen u.
Proof.
  intros Hs. unfold rtag, ropen. rewrite <- (Hs 0).
  f_equal. apply (@causal bool GAct true u). intros k Hk; lia.
Qed.
Lemma ctag_open (v : strat false) r : supports v r -> ctag r 0 = copen v.
Proof.
  intros Hs. unfold ctag, copen. rewrite <- (Hs 0).
  f_equal. apply (@causal bool GAct false v). intros k Hk; lia.
Qed.

Lemma peers_of_true (X : Fam GAct) r : supp X false r -> forall j, j <> true -> supp X j r.
Proof. intros H j Hj. destruct j; [contradiction|exact H]. Qed.
Lemma peers_of_false (X : Fam GAct) r : supp X true r -> forall j, j <> false -> supp X j r.
Proof. intros H j Hj. destruct j; [exact H|contradiction]. Qed.

(* the goals, spelled out *)
Definition rowGoal (p : play) : Prop :=
  (rtag p 0 = TB /\ ctag p 0 = TL) \/ (rtag p 0 = TC /\ ctag p 0 = TR) \/
  (isLR (ctag p 0) /\ (rtag p 0 = A0 \/ (rtag p 0 = A1 /\ Phi p))).
Definition colGoal (p : play) : Prop :=
  rtag p 0 = A0 \/ (rtag p 0 = A1 /\ isLR (ctag p 0)).
Lemma GG_row_elim p : GG true p ->
  (rtag p 0 = TB /\ ctag p 0 = TL) \/ (rtag p 0 = TC /\ ctag p 0 = TR) \/
  (isLR (ctag p 0) /\ (rtag p 0 = A0 \/ (rtag p 0 = A1 /\ Phi p))).
Proof. intros H; exact H. Qed.
Lemma GG_row_intro p :
  (rtag p 0 = TB /\ ctag p 0 = TL) \/ (rtag p 0 = TC /\ ctag p 0 = TR) \/
  (isLR (ctag p 0) /\ (rtag p 0 = A0 \/ (rtag p 0 = A1 /\ Phi p))) -> GG true p.
Proof. intros H; exact H. Qed.
Lemma GG_col_elim p : GG false p -> rtag p 0 = A0 \/ (rtag p 0 = A1 /\ isLR (ctag p 0)).
Proof. intros H; exact H. Qed.
Lemma GG_col_intro p : rtag p 0 = A0 \/ (rtag p 0 = A1 /\ isLR (ctag p 0)) -> GG false p.
Proof. intros H; exact H. Qed.

(* the installed constant strategies: all signals false *)
Definition r1 : strat true := constS true (A0, out0).
Definition r2 : strat false := constS false (TL, in0).

(* ---------------- from an agreement to a realizer ---------------------- *)
Section FromAgreement.
Variable X : Fam GAct.
Hypothesis HX : agreement GG X.

(* Row's admitted strategies open with A0 or A1 *)
Lemma row_open u : X true u -> ropen u = A0 \/ ropen u = A1.
Proof.
  intros Hu. destruct (HX false) as [[v Hv] Hiff].
  pose proof (proj1 (Hiff v) Hv (playOf u v) (playOf_col u v)
               (peers_of_false X (playOf u v) (ex_intro _ u (conj Hu (playOf_row u v))))) as HG.
  apply GG_col_elim in HG. rewrite (rtag_open u _ (playOf_row u v)) in HG. tauto.
Qed.

(* Column's admitted strategies open with L or R *)
Lemma col_open v : X false v -> isLR (copen v).
Proof.
  intros Hv. destruct (HX true) as [[u Hu] Hiff].
  pose proof (proj1 (Hiff u) Hu (playOf u v) (playOf_row u v)
               (peers_of_true X (playOf u v) (ex_intro _ v (conj Hv (playOf_col u v))))) as HG.
  apply GG_row_elim in HG. rewrite (ctag_open v _ (playOf_col u v)) in HG. unfold isLR in *. tauto.
Qed.

(* and every such strategy is admitted *)
Lemma col_all v : isLR (copen v) -> X false v.
Proof.
  intros HLR. apply (proj2 (proj2 (HX false) v)). intros r Hs Hpeers.
  destruct (Hpeers true diff_true_false) as [u [Hu Hsu]].
  apply GG_col_intro. rewrite (rtag_open u r Hsu), (ctag_open v r Hs).
  destruct (row_open u Hu) as [H|H]; rewrite H; [left; reflexivity|right; split; [reflexivity|exact HLR]].
Qed.

(* some admitted strategy of Row opens with A1: otherwise Z would be admitted *)
Lemma some_A1 : exists s, X true s /\ ropen s = A1.
Proof.
  apply NNPP; intros Hno.
  assert (HA0 : forall u, X true u -> ropen u = A0).
  { intros u Hu. destruct (row_open u Hu) as [H|H]; [exact H|]. exfalso; apply Hno; exists u; auto. }
  assert (HZ : X false (constS false (Z1, in0))).
  { apply (proj2 (proj2 (HX false) (constS false (Z1, in0)))). intros r _ Hpeers.
    destruct (Hpeers true diff_true_false) as [u [Hu Hsu]].
    apply GG_col_intro. rewrite (rtag_open u r Hsu), (HA0 u Hu). left; reflexivity. }
  destruct (col_open _ HZ) as [H|H]; cbv in H; discriminate H.
Qed.

(* Column plays L and the given data sequence, regardless of the history *)
Definition colData (w : nat -> In) : strat false :=
  @mkStrat bool GAct false
    (fun t _ => match t with 0 => (TL, in0) | S k => (TL, w k) end) (fun t p q _ => eq_refl).

Lemma to_realizer : exists f : Moore In Out, realizes task f.
Proof.
  destruct some_A1 as [s [Hs HsA1]].
  assert (Hc : forall t w w', (forall k, k < t -> w k = w' k) ->
            snd (s (S t) (playOf s (colData w)) : RTag * Out)
          = snd (s (S t) (playOf s (colData w')) : RTag * Out)).
  { intros t w w' H. f_equal. apply (@causal bool GAct true s). unfold playOf. apply out_agree.
    intros j k p Hk. destruct j; [reflexivity|].
    destruct k as [|k]; [reflexivity|].
    change (((TL, w k) : GAct false) = (TL, w' k)). rewrite (H k); [reflexivity|lia]. }
  exists (mkMoore (fun t w => snd (s (S t) (playOf s (colData w)) : RTag * Out)) Hc).
  intros w.
  assert (Hcol : X false (colData w)) by (apply col_all; left; reflexivity).
  pose proof (proj1 (proj2 (HX true) s) Hs (playOf s (colData w)) (playOf_row s (colData w))
               (peers_of_true X (playOf s (colData w))
                  (ex_intro _ (colData w) (conj Hcol (playOf_col s (colData w)))))) as HG.
  apply GG_row_elim in HG.
  rewrite (rtag_open s _ (playOf_row s (colData w))), HsA1 in HG.
  assert (HPhi : Phi (playOf s (colData w))).
  { destruct HG as [[H _]|[[H _]|[_ [H|[_ H]]]]]; try discriminate H. exact H. }
  assert (Heq : (fun t => (w t, snd (s (S t) (playOf s (colData w)) : RTag * Out)))
              = (fun t => (cin (playOf s (colData w)) (S t), rout (playOf s (colData w)) (S t)))).
  { extensionality t. f_equal.
    - exact (f_equal (@snd CTag In) (playOf_col s (colData w) (S t))).
    - exact (f_equal (@snd RTag Out) (playOf_row s (colData w) (S t))). }
  change (task (fun t => (w t, snd (s (S t) (playOf s (colData w)) : RTag * Out)))).
  rewrite Heq. exact HPhi.
Qed.
End FromAgreement.

(* ---------------- the candidate family --------------------------------- *)
(* Column opens with L or R; Row wins against all of those                 *)
Definition Y : Fam GAct :=
  fun b => match b as b0 return Strat GAct b0 -> Prop with
           | true => fun u => forall r, supports u r -> isLR (ctag r 0) -> GG true r
           | false => fun v => isLR (copen v)
           end.

Lemma Y_row_open u : Y true u -> ropen u = A0 \/ ropen u = A1.
Proof.
  intros Hu. destruct (ropen u) eqn:E; auto; exfalso.
  - assert (Hc : ctag (playOf u (constS false (TR, in0))) 0 = TR)
      by exact (ctag_open (constS false (TR, in0)) _ (playOf_col u _)).
    pose proof (Hu _ (playOf_row u (constS false (TR, in0))) (or_intror Hc)) as HG.
    apply GG_row_elim in HG. rewrite (rtag_open u _ (playOf_row u _)), E, Hc in HG.
    destruct HG as [[_ H]|[[H _]|[_ [H|[H _]]]]]; discriminate H.
  - assert (Hc : ctag (playOf u (constS false (TL, in0))) 0 = TL)
      by exact (ctag_open (constS false (TL, in0)) _ (playOf_col u _)).
    pose proof (Hu _ (playOf_row u (constS false (TL, in0))) (or_introl Hc)) as HG.
    apply GG_row_elim in HG. rewrite (rtag_open u _ (playOf_row u _)), E, Hc in HG.
    destruct HG as [[H _]|[[_ H]|[_ [H|[H _]]]]]; discriminate H.
Qed.

Lemma r1_in_Y : Y true r1.
Proof.
  change (forall r, supports r1 r -> isLR (ctag r 0) -> GG true r).
  intros r Hs HLR. apply GG_row_intro. right; right. split; [exact HLR|]. left.
  exact (rtag_open r1 r Hs).
Qed.
Lemma r2_in_Y : Y false r2.
Proof. change (isLR (copen r2)). left; reflexivity. Qed.

(* ---------------- from a realizer to an agreement ---------------------- *)
Section FromRealizer.
Variable f : Moore In Out.
Hypothesis Hf : realizes task f.

Definition sf_act (t : nat) (p : play) : GAct true :=
  match t with 0 => (A1, out0) | S k => (A0, f k (fun j => cin p (S j))) end.
Lemma sf_causal t p q : agree t p q -> sf_act t p = sf_act t q.
Proof.
  intros Ha. destruct t as [|k]; [reflexivity|]. unfold sf_act. apply f_equal.
  apply mo_causal. intros j Hj. unfold cin. rewrite (Ha (S j)); [reflexivity|lia].
Qed.
Definition sf : strat true := @mkStrat bool GAct true sf_act sf_causal.

Lemma sf_in_Y : Y true sf.
Proof.
  change (forall r, supports sf r -> isLR (ctag r 0) -> GG true r).
  intros r Hs HLR. apply GG_row_intro. right; right. split; [exact HLR|]. right.
  split; [exact (rtag_open sf r Hs)|].
  assert (Heq : (fun t => (cin r (S t), rout r (S t)))
              = (fun t => (cin r (S t), f t (fun j => cin r (S j))))).
  { extensionality t. apply f_equal. symmetry.
    exact (f_equal (@snd RTag Out) (Hs (S t))). }
  unfold Phi. rewrite Heq. exact (Hf (fun j => cin r (S j))).
Qed.

Lemma Y_agreement : agreement GG Y.
Proof.
  intros [|].
  - split; [exists r1; exact r1_in_Y|]. intros u; split.
    + intros Hu r Hs Hpeers.
      destruct (Hpeers false diff_false_true) as [v [Hv Hsv]].
      apply (Hu r Hs). rewrite (ctag_open v r Hsv). exact Hv.
    + intros HF. change (forall r, supports u r -> isLR (ctag r 0) -> GG true r).
      intros r Hs HLR. apply (HF r Hs). apply peers_of_true.
      exists (openloop bool GAct false r). split; [|apply openloop_supports].
      exact HLR.
  - split; [exists r2; exact r2_in_Y|]. intros v; split.
    + intros Hv r Hs Hpeers.
      destruct (Hpeers true diff_true_false) as [u [Hu Hsu]].
      apply GG_col_intro. rewrite (rtag_open u r Hsu).
      destruct (Y_row_open u Hu) as [H|H]; rewrite H; [left; reflexivity|].
      right; split; [reflexivity|]. rewrite (ctag_open v r Hs). exact Hv.
    + intros HF.
      pose proof (HF (playOf sf v) (playOf_col sf v)
                   (peers_of_false Y (playOf sf v)
                      (ex_intro _ sf (conj sf_in_Y (playOf_row sf v))))) as HG.
      apply GG_col_elim in HG. rewrite (rtag_open sf _ (playOf_row sf v)) in HG.
      rewrite (ctag_open v _ (playOf_col sf v)) in HG.
      destruct HG as [H|[_ H]]; [cbv in H; discriminate H|exact H].
Qed.
End FromRealizer.

(* ---------------- Proposition 39 --------------------------------------- *)

Theorem gadget_existence :
  (exists X, agreement GG X) <-> (exists f : Moore In Out, realizes task f).
Proof.
  split.
  - intros [X HX]. exact (to_realizer X HX).
  - intros [f Hf]. exists Y. exact (Y_agreement f Hf).
Qed.

(* every agreement is the candidate family, so the agreement is unique *)
Theorem gadget_unique (X : Fam GAct) : agreement GG X -> forall b (u : strat b), X b u <-> Y b u.
Proof.
  intros HX b u. destruct b.
  - split.
    + intros Hu. change (forall r, supports u r -> isLR (ctag r 0) -> GG true r).
      intros r Hs HLR. apply (proj1 (proj2 (HX true) u) Hu r Hs). apply peers_of_true.
      exists (openloop bool GAct false r). split; [|apply openloop_supports].
      apply (col_all X HX). exact HLR.
    + intros Hu. apply (proj2 (proj2 (HX true) u)). intros r Hs Hpeers.
      destruct (Hpeers false diff_false_true) as [v [Hv Hsv]].
      apply (Hu r Hs). rewrite (ctag_open v r Hsv). exact (col_open X HX v Hv).
  - split; [exact (col_open X HX u)|exact (col_all X HX u)].
Qed.

Theorem gadget_extension :
  (exists X, agreement GG X /\ X true r1 /\ X false r2) <->
  (exists f : Moore In Out, realizes task f).
Proof.
  split.
  - intros [X [HX _]]. exact (to_realizer X HX).
  - intros [f Hf]. exists Y. split; [exact (Y_agreement f Hf)|].
    split; [exact r1_in_Y|exact r2_in_Y].
Qed.

(* the installed profile wins *)
Theorem installed_profile_wins : GG true (playOf r1 r2) /\ GG false (playOf r1 r2).
Proof.
  assert (H1 : rtag (playOf r1 r2) 0 = A0) by exact (rtag_open r1 _ (playOf_row r1 r2)).
  assert (H2 : ctag (playOf r1 r2) 0 = TL) by exact (ctag_open r2 _ (playOf_col r1 r2)).
  split.
  - apply GG_row_intro. rewrite H1, H2. right; right; split; left; reflexivity.
  - apply GG_col_intro. rewrite H1. left; reflexivity.
Qed.

(* restriction (2): no agent can enforce its goal *)
Theorem row_cannot_enforce (u : strat true) : ~ Enf bool GAct GG true u.
Proof.
  intros He.
  pose proof (He (playOf u (constS false (Z1, in0))) (playOf_row u _)) as HG.
  apply GG_row_elim in HG.
  rewrite (ctag_open (constS false (Z1, in0)) _ (playOf_col u _)) in HG.
  change (copen (constS false (Z1, in0))) with Z1 in HG. unfold isLR in HG.
  destruct HG as [[_ H]|[[_ H]|[[H|H] _]]]; discriminate H.
Qed.
Theorem column_cannot_enforce (v : strat false) : ~ Enf bool GAct GG false v.
Proof.
  intros He.
  pose proof (He (playOf (constS true (TB, out0)) v) (playOf_col _ v)) as HG.
  apply GG_col_elim in HG.
  rewrite (rtag_open (constS true (TB, out0)) _ (playOf_row _ v)) in HG.
  change (ropen (constS true (TB, out0))) with TB in HG.
  destruct HG as [H|[H _]]; discriminate H.
Qed.

(* restriction (3): no winning profile is secure.  Row has a deviation that
   keeps its own goal and makes Column lose.                                *)
Theorem no_secure_profile (u : strat true) (v : strat false) :
  GG true (playOf u v) -> GG false (playOf u v) ->
  exists u' : strat true, GG true (playOf u' v) /\ ~ GG false (playOf u' v).
Proof.
  intros H1 H2.
  assert (Hc : isLR (copen v)).
  { rewrite <- (ctag_open v _ (playOf_col u v)). apply GG_row_elim in H1. apply GG_col_elim in H2.
    destruct H1 as [[Hb _]|[[Hb _]|[H _]]]; [| |exact H].
    - rewrite Hb in H2. destruct H2 as [H|[H _]]; discriminate H.
    - rewrite Hb in H2. destruct H2 as [H|[H _]]; discriminate H. }
  assert (Hdev : forall tg, (tg = TB /\ copen v = TL) \/ (tg = TC /\ copen v = TR) ->
            GG true (playOf (constS true (tg, out0)) v) /\
            ~ GG false (playOf (constS true (tg, out0)) v)).
  { intros tg Htg.
    assert (Hr : rtag (playOf (constS true (tg, out0)) v) 0 = tg)
      by exact (rtag_open (constS true (tg, out0)) _ (playOf_row _ v)).
    assert (Hcc : ctag (playOf (constS true (tg, out0)) v) 0 = copen v)
      by exact (ctag_open v _ (playOf_col _ v)).
    split.
    - apply GG_row_intro. rewrite Hr, Hcc.
      destruct Htg as [[Ht Hv]|[Ht Hv]]; rewrite Ht, Hv; [left; split; reflexivity|right; left; split; reflexivity].
    - intros HG. apply GG_col_elim in HG. rewrite Hr in HG.
      destruct Htg as [[Ht _]|[Ht _]]; rewrite Ht in HG; destruct HG as [H|[H _]]; discriminate H. }
  destruct Hc as [HL|HR].
  - exists (constS true (TB, out0)). apply Hdev. left; split; [reflexivity|exact HL].
  - exists (constS true (TC, out0)). apply Hdev. right; split; [reflexivity|exact HR].
Qed.

End Gadget.
