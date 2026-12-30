(* Necessity in Theorem 23 and Proposition 26: every agreement that extends
   the lists yields a sound menu tree, and equals the sets induced by that
   tree and a suitable assignment.                                          *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality PropExtensionality.
Require Import Core Tree.

Section Necessity.

Variable I : Type.
Variable Act : I -> Type.
Variable G : I -> Play Act -> Prop.
Variable R : Fam Act.
Variable X : Fam Act.

Local Notation play := (Play Act).
Local Notation strat := (Strat Act).

Hypothesis HX : agreement G X.
Hypothesis HR : forall i (u : strat i), R i u -> X i u.

(* some admitted strategy of each agent *)
Definition a0 (i : I) : strat i :=
  proj1_sig (constructive_indefinite_description _ (proj1 (HX i))).
Lemma a0_adm i : X i (a0 i).
Proof. unfold a0. apply proj2_sig. Qed.

Lemma retainedTo_agree n p q : agree n p q -> retainedTo X n p -> retainedTo X n q.
Proof.
  intros Ha H i. destruct (H i) as [u [Hu Hs]]. exists u; split; [exact Hu|].
  apply supportsTo_agree with p; assumption.
Qed.
Lemma retainedTo_le m n r : m <= n -> retainedTo X n r -> retainedTo X m r.
Proof.
  intros Hm H i. destruct (H i) as [u [Hu Hs]]. exists u; split; [exact Hu|].
  apply supportsTo_le with n; assumption.
Qed.
Lemma retainedTo_0 r : retainedTo X 0 r.
Proof. intros i. exists (a0 i); split; [apply a0_adm|]. intros t Ht; lia. Qed.

(* menus of the agreement (everything at histories that are not retained) *)
Definition menuX (i : I) (n : nat) (r : play) (a : Act i) : Prop :=
  retainedTo X n r -> exists u : strat i, X i u /\ supportsTo u n r /\ u n r = a.

Lemma menuX_causal i n p q a : agree n p q -> menuX i n p a -> menuX i n q a.
Proof.
  intros Ha H Hq.
  destruct (H (retainedTo_agree n q p (agree_sym Ha) Hq)) as [u [Hu [Hs He]]].
  exists u; split; [exact Hu|split].
  - apply supportsTo_agree with p; assumption.
  - rewrite <- He. symmetry. apply causal; exact Ha.
Qed.

(* a canonical admitted strategy supporting the first n letters of r *)
Definition pick (i : I) (n : nat) (r : play) : strat i :=
  epsilon (inhabits (a0 i)) (fun u : strat i => X i u /\ supportsTo u n r).
Lemma pick_spec i n r : suppTo X i n r -> X i (pick i n r) /\ supportsTo (pick i n r) n r.
Proof. intros H. unfold pick. apply epsilon_spec. exact H. Qed.
Lemma pick_agree i n p q : agree n p q -> pick i n p = pick i n q.
Proof.
  intros Ha. unfold pick. f_equal. extensionality u.
  apply propositional_extensionality; split; intros [H1 H2]; split; try exact H1.
  - apply supportsTo_agree with p; assumption.
  - apply supportsTo_agree with q; [apply agree_sym; exact Ha|exact H2].
Qed.

(* the strategy associated with each history: inherited along defaults *)
Fixpoint alpha (i : I) (n : nat) (r : play) {struct n} : strat i :=
  match n with
  | 0 => a0 i
  | S m => if excluded_middle_informative ((alpha i m r) m r = r m i)
           then alpha i m r else pick i (S m) r
  end.

Lemma alpha_agree i n : forall p q, agree n p q -> alpha i n p = alpha i n q.
Proof.
  induction n as [|m IH]; intros p q Ha; [reflexivity|]. simpl.
  assert (Hm : agree m p q) by (apply agree_le with (S m); [lia|exact Ha]).
  rewrite (IH p q Hm).
  assert (Hiff : (alpha i m q) m p = p m i <-> (alpha i m q) m q = q m i).
  { rewrite (causal (alpha i m q) (t:=m) (p:=p) (q:=q) Hm). rewrite (Ha m); [tauto|lia]. }
  destruct (excluded_middle_informative ((alpha i m q) m p = p m i)) as [H1|H1];
  destruct (excluded_middle_informative ((alpha i m q) m q = q m i)) as [H2|H2];
  try reflexivity; try tauto.
  apply pick_agree; exact Ha.
Qed.

Lemma alpha_spec i n : forall r, retainedTo X n r -> X i (alpha i n r) /\ supportsTo (alpha i n r) n r.
Proof.
  induction n as [|m IH]; intros r Hr.
  - split; [apply a0_adm|intros t Ht; lia].
  - simpl. destruct (excluded_middle_informative ((alpha i m r) m r = r m i)) as [He|Hne].
    + destruct (IH r (retainedTo_le m (S m) r (Nat.le_succ_diag_r m) Hr)) as [H1 H2].
      split; [exact H1|]. intros t Ht.
      destruct (Nat.eq_dec t m) as [->|Hd]; [exact He|apply H2; lia].
    + apply pick_spec. apply Hr.
Qed.

Definition dfltX (i : I) (n : nat) (r : play) : Act i := (alpha i n r) n r.

Lemma dfltX_causal i n p q : agree n p q -> dfltX i n p = dfltX i n q.
Proof.
  intros Ha. unfold dfltX. rewrite (alpha_agree i n p q Ha). apply causal; exact Ha.
Qed.
Lemma dfltX_menu i n p : menuX i n p (dfltX i n p).
Proof.
  intros Hr. exists (alpha i n p). destruct (alpha_spec i n p Hr) as [H1 H2].
  split; [exact H1|split; [exact H2|reflexivity]].
Qed.

(* the menu tree of the agreement *)
Definition TX : Tree Act := mkTree Act menuX dfltX menuX_causal dfltX_causal dfltX_menu.

(* Lemma 19: the tree retains exactly the histories retained by X *)
Lemma retained_iff n : forall r, retained Act TX n r <-> retainedTo X n r.
Proof.
  induction n as [|n IH]; intros r.
  - split; [intros _; apply retainedTo_0|intros _ k Hk; lia].
  - split.
    + intros H i.
      assert (Hn : retained Act TX n r) by (apply retained_le with (S n); [lia|exact H]).
      pose proof (proj1 (IH r) Hn) as HXn.
      destruct (H n (Nat.lt_succ_diag_r n) i HXn) as [u [Hu [Hs He]]].
      exists u; split; [exact Hu|]. intros t Ht.
      destruct (Nat.eq_dec t n) as [->|Hd]; [exact He|apply Hs; lia].
    + intros H.
      assert (HXn : retainedTo X n r) by (apply retainedTo_le with (S n); [lia|exact H]).
      apply retained_S; [apply IH; exact HXn|].
      intros i _. destruct (H i) as [u [Hu Hs]].
      exists u; split; [exact Hu|split].
      * apply supportsTo_le with (S n); [lia|exact Hs].
      * apply Hs; lia.
Qed.

Lemma branch_iff r : branch Act TX r <-> retainedBranch X r.
Proof.
  split.
  - intros H n. apply retained_iff. apply branch_retained; exact H.
  - intros H. apply retained_branch. intros n. apply retained_iff. apply H.
Qed.

(* eventual defaults or an installed strategy give support *)
Lemma alpha_stable i r t0 : (forall t, t0 <= t -> r t i = dfltX i t r) ->
  forall t, t0 <= t -> alpha i t r = alpha i t0 r.
Proof.
  intros Hd t Ht. induction Ht as [|t Ht IH]; [reflexivity|].
  simpl. destruct (excluded_middle_informative ((alpha i t r) t r = r t i)) as [_|Hne]; [exact IH|].
  exfalso; apply Hne. symmetry. apply (Hd t Ht).
Qed.

Lemma ET_supp i r : branch Act TX r -> Edef Act TX i r \/ Tinst Act R i r -> supp X i r.
Proof.
  intros Hb [[t0 Hd]|[u [Hu Hs]]].
  - exists (alpha i t0 r).
    pose proof (proj1 (branch_iff r) Hb) as Hrb.
    destruct (alpha_spec i t0 r (Hrb t0)) as [H1 H2]. split; [exact H1|].
    intros t. destruct (le_lt_dec t0 t) as [Hge|Hlt]; [|apply H2; exact Hlt].
    rewrite <- (alpha_stable i r t0 Hd t Hge). symmetry. apply (Hd t Hge).
  - exists u; split; [apply HR; exact Hu|exact Hs].
Qed.

(* Theorem 23, necessity *)
Theorem necessity : sound Act G R TX.
Proof.
  split; [|split].
  - (* retention *)
    intros n r _ i u Hu Hs _. exists u; split; [apply HR; exact Hu|split; [exact Hs|reflexivity]].
  - (* exclusion *)
    intros n r Hret i x Hnm. apply NNPP; intros Hno. apply Hnm.
    assert (Hall : forall p, agree n p r -> p n i = x ->
              (forall j, j <> i -> menuX j n r (p n j)) -> W Act G i (S n) p).
    { intros p H1 H2 H3. apply NNPP; intros HnW. apply Hno. exists p. auto. }
    clear Hno Hnm. intros HXn.
    destruct (HXn i) as [u [Hu Hsu]].
    pose (good := fun p : play => agree n p r /\ p n i = x /\ forall j, j <> i -> menuX j n r (p n j)).
    pose (sigma := fun p : play => epsilon (inhabits u)
            (fun s : strat i => forall q, agree (S n) q p ->
                                 (forall t, S n <= t -> s t q = q t i) -> G i q)).
    assert (sigma_agree : forall p q, agree (S n) p q -> sigma p = sigma q).
    { intros p q Ha. unfold sigma. f_equal. extensionality s.
      apply propositional_extensionality; split; intros H q' Hq'.
      - apply H. apply agree_trans with q; [exact Hq'|apply agree_sym; exact Ha].
      - apply H. apply agree_trans with p; [exact Hq'|exact Ha]. }
    assert (good_agree : forall p q, agree (S n) p q -> good p -> good q).
    { intros p q Ha [H1 [H2 H3]]. split; [|split].
      - apply agree_trans with p; [apply agree_sym; apply agree_le with (S n); [lia|exact Ha]|exact H1].
      - rewrite <- (Ha n); [exact H2|lia].
      - intros j Hj. rewrite <- (Ha n); [apply H3; exact Hj|lia]. }
    pose (act' := fun (t : nat) (p : play) =>
      if excluded_middle_informative (t = n /\ agree n p r) then x
      else if excluded_middle_informative (S n <= t /\ good p) then sigma p t p
      else u t p).
    assert (causal' : forall t p q, agree t p q -> act' t p = act' t q).
    { intros t p q Ha. unfold act'.
      destruct (excluded_middle_informative (t = n /\ agree n p r)) as [[E1 A1]|N1];
      destruct (excluded_middle_informative (t = n /\ agree n q r)) as [[E2 A2]|N2].
      - reflexivity.
      - exfalso; apply N2; split; [exact E1|]. subst t.
        apply agree_trans with p; [apply agree_sym; exact Ha|exact A1].
      - exfalso; apply N1; split; [exact E2|]. subst t.
        apply agree_trans with q; [exact Ha|exact A2].
      - destruct (excluded_middle_informative (S n <= t /\ good p)) as [[L1 G1]|M1];
        destruct (excluded_middle_informative (S n <= t /\ good q)) as [[L2 G2]|M2].
        + rewrite (sigma_agree p q (agree_le L1 Ha)). apply causal; exact Ha.
        + exfalso; apply M2; split; [exact L1|]. apply good_agree with p; [apply agree_le with t; assumption|exact G1].
        + exfalso; apply M1; split; [exact L2|]. apply good_agree with q; [apply agree_sym; apply agree_le with t; assumption|exact G2].
        + apply causal; exact Ha. }
    pose (u' := @mkStrat I Act i act' causal').
    (* u' is admitted *)
    assert (Hu' : X i u').
    { apply (proj2 (HX i)). intros p Hsp Hpeers.
      destruct (classic (agree n p r)) as [Hpr|Hpr].
      - assert (Hx : p n i = x).
        { rewrite <- (Hsp n). simpl. unfold act'.
          destruct (excluded_middle_informative (n = n /\ agree n p r)) as [_|N]; [reflexivity|].
          exfalso; apply N; split; [reflexivity|exact Hpr]. }
        assert (Hg : good p).
        { split; [exact Hpr|split; [exact Hx|]]. intros j Hj _.
          destruct (Hpeers j Hj) as [v [Hv Hsv]]. exists v; split; [exact Hv|split].
          - apply supportsTo_agree with p; [exact Hpr|apply supports_To; exact Hsv].
          - rewrite <- (Hsv n). symmetry. apply causal; exact Hpr. }
        destruct Hg as [Hg1 [Hg2 Hg3]].
        pose proof (Hall p Hg1 Hg2 Hg3) as HW.
        assert (Hsig : forall q, agree (S n) q p ->
                  (forall t, S n <= t -> sigma p t q = q t i) -> G i q).
        { unfold sigma. apply epsilon_spec. exact HW. }
        apply Hsig; [apply agree_refl|]. intros t Ht.
        rewrite <- (Hsp t). simpl. unfold act'.
        destruct (excluded_middle_informative (t = n /\ agree n p r)) as [[E _]|_]; [lia|].
        destruct (excluded_middle_informative (S n <= t /\ good p)) as [_|M]; [reflexivity|].
        exfalso; apply M; split; [exact Ht|]. split; [exact Hg1|split; [exact Hg2|exact Hg3]].
      - assert (Hsu' : supports u p).
        { intros t. rewrite <- (Hsp t). simpl. unfold act'.
          destruct (excluded_middle_informative (t = n /\ agree n p r)) as [[_ A]|_]; [contradiction|].
          destruct (excluded_middle_informative (S n <= t /\ good p)) as [[_ [A _]]|_]; [contradiction|].
          reflexivity. }
        apply (proj1 (proj2 (HX i) u) Hu p Hsu' Hpeers). }
    exists u'. split; [exact Hu'|split].
    + intros t Ht. simpl. unfold act'.
      destruct (excluded_middle_informative (t = n /\ agree n r r)) as [[E _]|_]; [lia|].
      destruct (excluded_middle_informative (S n <= t /\ good r)) as [[L _]|_]; [lia|].
      apply Hsu; exact Ht.
    + simpl. unfold act'.
      destruct (excluded_middle_informative (n = n /\ agree n r r)) as [_|N]; [reflexivity|].
      exfalso; apply N; split; [reflexivity|apply agree_refl].
  - (* infinite branches *)
    intros r Hb Hall.
    destruct (unique_responsibility HX (proj1 (branch_iff r) Hb)) as [[_ Hw]|[i [Hns [HnG _]]]]; [exact Hw|].
    exfalso. destruct (Hall i) as [HG|HET]; [exact (HnG HG)|].
    apply Hns. apply ET_supp; assumption.
Qed.

(* ------------------------------------------------------------------ *)
(* Proposition 26: X is induced by its menu tree and an assignment      *)

Variable i0 : I.                      (* there is at least one agent *)

Lemma responsible_exists r : exists i, branch Act TX r -> ~ wins G r -> ~ supp X i r.
Proof.
  destruct (classic (branch Act TX r /\ ~ wins G r)) as [[Hb Hl]|Hn].
  - destruct (unique_responsibility HX (proj1 (branch_iff r) Hb)) as [[_ Hw]|[i [Hns _]]]; [contradiction|].
    exists i; intros _ _; exact Hns.
  - exists i0. intros Hb Hl. exfalso; apply Hn; split; assumption.
Qed.

Theorem recover :
  exists c : play -> I,
    assignment Act G R TX c /\ forall i (u : strat i), X i u <-> XT Act G TX c i u.
Proof.
  destruct (choice (fun r i => branch Act TX r -> ~ wins G r -> ~ supp X i r) responsible_exists) as [c Hc].
  exists c.
  assert (Hass : assignment Act G R TX c).
  { intros r Hb Hl. pose proof (Hc r Hb Hl) as Hns.
    destruct (unique_responsibility HX (proj1 (branch_iff r) Hb)) as [[_ Hw]|[i [_ [HnG Hoth]]]]; [contradiction|].
    assert (Hci : c r = i).
    { apply NNPP; intros Hne. apply Hns. apply Hoth. exact Hne. }
    rewrite Hci in *. split; [exact HnG|].
    split; intros H; apply Hns; apply ET_supp; auto. }
  split; [exact Hass|].
  intros i u; split.
  - intros Hu. split.
    + intros n r _ Hs _. exists u; split; [exact Hu|split; [exact Hs|reflexivity]].
    + intros r Hb Hs Hl Heq. apply (Hc r Hb Hl). rewrite Heq. exists u; split; assumption.
  - intros [Hm Hbt]. apply NNPP; intros HnX.
    assert (HnF : ~ F G X u) by (intros H; apply HnX; apply (proj2 (HX i)); exact H).
    unfold F in HnF.
    apply not_all_ex_not in HnF. destruct HnF as [p Hp].
    apply imply_to_and in Hp. destruct Hp as [Hsp Hp].
    apply imply_to_and in Hp. destruct Hp as [Hpeers HnG].
    (* p is a retained branch *)
    assert (Hrb : retainedBranch X p).
    { intros n. induction n as [|n IH]; [apply retainedTo_0|].
      intros j. destruct (classic (j = i)) as [->|Hne].
      - destruct (Hm n p (proj2 (retained_iff n p) IH) (supports_To (n:=n) Hsp) IH) as [w [Hw [Hsw He]]].
        exists w; split; [exact Hw|]. intros t Ht.
        destruct (Nat.eq_dec t n) as [->|Hd]; [rewrite He; apply Hsp|apply Hsw; lia].
      - destruct (Hpeers j Hne) as [v [Hv Hsv]]. exists v; split; [exact Hv|apply supports_To; exact Hsv]. }
    pose proof (proj2 (branch_iff p) Hrb) as Hb.
    assert (Hl : ~ wins G p) by (intros Hw; apply HnG, Hw).
    apply (Hbt p Hb Hsp Hl).
    apply NNPP; intros Hne. apply (Hc p Hb Hl). apply Hpeers. exact Hne.
Qed.

End Necessity.
