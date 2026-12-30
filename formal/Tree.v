(* Menu trees: definitions, and sufficiency in Theorem 23 (a sound menu tree
   with an assignment induces an exact agreement that extends the lists).   *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality.
Require Import Core.

Section Trees.

Variable I : Type.
Variable Act : I -> Type.
Variable G : I -> Play Act -> Prop.
Variable R : Fam Act.                 (* installed strategies (the lists)  *)

Local Notation play := (Play Act).
Local Notation strat := (Strat Act).

(* A menu tree labels every history (n, p) with menus and defaults. *)
Record Tree : Type := mkTree {
  menu : forall i : I, nat -> play -> Act i -> Prop;
  dflt : forall i : I, nat -> play -> Act i;
  menu_causal : forall i n p q a, agree n p q -> menu i n p a -> menu i n q a;
  dflt_causal : forall i n p q, agree n p q -> dflt i n p = dflt i n q;
  dflt_menu : forall i n p, menu i n p (dflt i n p) }.

Variable T : Tree.

Definition retained (n : nat) (r : play) : Prop :=
  forall k, k < n -> forall i, menu T i k r (r k i).
Definition branch (r : play) : Prop := forall k i, menu T i k r (r k i).
Definition Edef (i : I) (r : play) : Prop :=
  exists t0, forall t, t0 <= t -> r t i = dflt T i t r.
Definition Tinst (i : I) (r : play) : Prop := exists u, R i u /\ supports u r.
Definition wins (r : play) : Prop := forall i, G i r.

(* agent i can enforce its goal from the history (n, r) *)
Definition W (i : I) (n : nat) (r : play) : Prop :=
  exists s : strat i,
    forall p, agree n p r -> (forall t, n <= t -> s t p = p t i) -> G i p.

Definition Retention : Prop :=
  forall n r, retained n r -> forall i (u : strat i),
    R i u -> supportsTo u n r -> menu T i n r (u n r).
Definition Exclusion : Prop :=
  forall n r, retained n r -> forall i (x : Act i), ~ menu T i n r x ->
    exists p, agree n p r /\ p n i = x /\
              (forall j, j <> i -> menu T j n r (p n j)) /\ ~ W i (S n) p.
Definition BranchCond : Prop :=
  forall r, branch r -> (forall i, G i r \/ Edef i r \/ Tinst i r) -> wins r.
Definition sound : Prop := Retention /\ Exclusion /\ BranchCond.

(* agents that may be held responsible for a losing branch *)
Definition Bset (i : I) (r : play) : Prop := ~ G i r /\ ~ Edef i r /\ ~ Tinst i r.

Variable c : play -> I.               (* the assignment *)
Definition assignment : Prop := forall r, branch r -> ~ wins r -> Bset (c r) r.

Definition menuTest (i : I) (u : strat i) : Prop :=
  forall n r, retained n r -> supportsTo u n r -> menu T i n r (u n r).
Definition branchTest (i : I) (u : strat i) : Prop :=
  forall r, branch r -> supports u r -> ~ wins r -> c r <> i.
Definition XT : Fam Act := fun i u => menuTest i u /\ branchTest i u.

(* -------------------------------------------------------------------- *)
(* basic facts about retained histories                                  *)

Lemma retained_agree n p q : agree n p q -> retained n p -> retained n q.
Proof.
  intros Ha Hp k Hk i. rewrite <- (Ha k Hk).
  apply menu_causal with p; [apply agree_le with n; [lia|exact Ha]|apply Hp; exact Hk].
Qed.
Lemma retained_le m n r : m <= n -> retained n r -> retained m r.
Proof. intros Hm H k Hk i; apply H; lia. Qed.
Lemma branch_retained n r : branch r -> retained n r.
Proof. intros H k _ i; apply H. Qed.
Lemma retained_S n r : retained n r -> (forall i, menu T i n r (r n i)) -> retained (S n) r.
Proof.
  intros H Hn k Hk i. destruct (Nat.eq_dec k n) as [->|Hne]; [apply Hn|apply H; lia].
Qed.
Lemma retained_branch r : (forall n, retained n r) -> branch r.
Proof. intros H k i; apply (H (S k)); lia. Qed.

(* -------------------------------------------------------------------- *)
(* three ways to build strategies                                        *)

(* always play the default *)
Definition deflt (i : I) : strat i := @mkStrat I Act i (dflt T i) (dflt_causal T i).

(* follow r up to and including round n, then play defaults *)
Definition followTo_act (i : I) (r : play) (n t : nat) (p : play) : Act i :=
  if excluded_middle_informative (t <= n /\ agree t p r) then r t i else dflt T i t p.
Lemma followTo_causal i r n t p q : agree t p q -> followTo_act i r n t p = followTo_act i r n t q.
Proof.
  intros Ha. unfold followTo_act.
  destruct (excluded_middle_informative (t <= n /\ agree t p r)) as [[H1 H2]|Hp];
  destruct (excluded_middle_informative (t <= n /\ agree t q r)) as [[H3 H4]|Hq].
  - reflexivity.
  - exfalso; apply Hq; split; [exact H1|].
    apply agree_trans with p; [apply agree_sym; exact Ha|exact H2].
  - exfalso; apply Hp; split; [exact H3|]. apply agree_trans with q; [exact Ha|exact H4].
  - apply dflt_causal; exact Ha.
Qed.
Definition followTo (i : I) (r : play) (n : nat) : strat i :=
  @mkStrat I Act i (followTo_act i r n) (followTo_causal i r n).

(* follow r forever; play defaults at histories off r *)
Definition followAll_act (i : I) (r : play) (t : nat) (p : play) : Act i :=
  if excluded_middle_informative (agree t p r) then r t i else dflt T i t p.
Lemma followAll_causal i r t p q : agree t p q -> followAll_act i r t p = followAll_act i r t q.
Proof.
  intros Ha. unfold followAll_act.
  destruct (excluded_middle_informative (agree t p r)) as [Hp|Hp];
  destruct (excluded_middle_informative (agree t q r)) as [Hq|Hq].
  - reflexivity.
  - exfalso; apply Hq. apply agree_trans with p; [apply agree_sym; exact Ha|exact Hp].
  - exfalso; apply Hp. apply agree_trans with q; [exact Ha|exact Hq].
  - apply dflt_causal; exact Ha.
Qed.
Definition followAll (i : I) (r : play) : strat i :=
  @mkStrat I Act i (followAll_act i r) (followAll_causal i r).

(* behave like w, except that along the play q the strategy follows q *)
Definition graft_act (j : I) (w : strat j) (q : play) (t : nat) (p : play) : Act j :=
  if excluded_middle_informative (agree t p q) then q t j else w t p.
Lemma graft_causal j w q t p p' : agree t p p' -> graft_act j w q t p = graft_act j w q t p'.
Proof.
  intros Ha. unfold graft_act.
  destruct (excluded_middle_informative (agree t p q)) as [Hp|Hp];
  destruct (excluded_middle_informative (agree t p' q)) as [Hq|Hq].
  - reflexivity.
  - exfalso; apply Hq. apply agree_trans with p; [apply agree_sym; exact Ha|exact Hp].
  - exfalso; apply Hp. apply agree_trans with p'; [exact Ha|exact Hq].
  - apply causal; exact Ha.
Qed.
Definition graft (j : I) (w : strat j) (q : play) : strat j :=
  @mkStrat I Act j (graft_act j w q) (graft_causal j w q).

(* -------------------------------------------------------------------- *)
Section Sufficiency.
Hypothesis Hsound : sound.
Hypothesis Hc : assignment.

(* a strategy that passes the menu test and supports only branches with
   E_i or T_i is admitted                                                *)
Lemma admit_by_ET i (u : strat i) :
  menuTest i u -> (forall r, branch r -> supports u r -> Edef i r \/ Tinst i r) -> XT i u.
Proof.
  intros Hm Het; split; [exact Hm|].
  intros r Hb Hs Hl Heq. destruct (Hc r Hb Hl) as [_ [HnE HnT]].
  rewrite Heq in HnE, HnT. destruct (Het r Hb Hs); contradiction.
Qed.

(* Lemma 25(1) *)
Lemma lists_admitted i (u : strat i) : R i u -> XT i u.
Proof.
  intros HR. apply admit_by_ET.
  - intros n r Hret Hs. destruct Hsound as [Hret' _]. apply Hret'; assumption.
  - intros r _ Hs. right. exists u; split; assumption.
Qed.

Lemma deflt_admitted i : XT i (deflt i).
Proof.
  apply admit_by_ET.
  - intros n r _ _. simpl. apply dflt_menu.
  - intros r _ Hs. left. exists 0. intros t _. symmetry. apply (Hs t).
Qed.

(* Lemma 25(2): a retained history and a menu action at it are realized *)
Lemma realize i n r :
  retained n r -> menu T i n r (r n i) ->
  exists u : strat i, XT i u /\ supportsTo u (S n) r.
Proof.
  intros Hret Hmenu. exists (followTo i r n). split.
  - apply admit_by_ET.
    + intros m p Hp Hs. simpl. unfold followTo_act.
      destruct (excluded_middle_informative (m <= n /\ agree m p r)) as [[Hm Ha]|_].
      * apply menu_causal with r; [apply agree_sym; exact Ha|].
        destruct (Nat.eq_dec m n) as [->|Hne]; [exact Hmenu|apply Hret; lia].
      * apply dflt_menu.
    + intros p _ Hs. left. exists (S n). intros t Ht.
      rewrite <- (Hs t). simpl. unfold followTo_act.
      destruct (excluded_middle_informative (t <= n /\ agree t p r)) as [[Hle _]|_]; [lia|reflexivity].
  - intros t Ht. simpl. unfold followTo_act.
    destruct (excluded_middle_informative (t <= n /\ agree t r r)) as [_|H]; [reflexivity|].
    exfalso; apply H; split; [lia|apply agree_refl].
Qed.

(* Lemma 25(3), the direction that needs a construction *)
Lemma branch_support i r :
  branch r -> (~ wins r -> c r <> i) -> exists u : strat i, XT i u /\ supports u r.
Proof.
  intros Hb Hci. exists (followAll i r). split.
  - split.
    + intros m p Hp Hs. simpl. unfold followAll_act.
      destruct (excluded_middle_informative (agree m p r)) as [Ha|_].
      * apply menu_causal with r; [apply agree_sym; exact Ha|apply Hb].
      * apply dflt_menu.
    + intros p Hbp Hs Hl Heq.
      destruct (classic (p = r)) as [->|Hne]; [exact (Hci Hl Heq)|].
      destruct (firstDiff_exists Hne) as [k [Hd Hk]].
      destruct (Hc p Hbp Hl) as [_ [HnE _]]. rewrite Heq in HnE. apply HnE.
      exists (S k). intros t Ht. rewrite <- (Hs t). simpl. unfold followAll_act.
      destruct (excluded_middle_informative (agree t p r)) as [Ha|_]; [|reflexivity].
      exfalso; apply Hd. apply Ha; lia.
  - intros t. simpl. unfold followAll_act.
    destruct (excluded_middle_informative (agree t r r)) as [_|H]; [reflexivity|].
    exfalso; apply H, agree_refl.
Qed.

(* every play produced by admitted strategies is a branch *)
Lemma admitted_branch r : (forall j, supp XT j r) -> branch r.
Proof.
  intros Hall. apply retained_branch. intros n. induction n as [|n IH].
  - intros k Hk; lia.
  - apply retained_S; [exact IH|]. intros j.
    destruct (Hall j) as [v [[Hm _] Hs]]. rewrite <- (Hs n).
    apply Hm; [exact IH|apply supports_To; exact Hs].
Qed.

(* compatibility: admitted profiles win *)
Lemma compatible i (u : strat i) : XT i u -> F G XT u.
Proof.
  intros HXu r Hs Hpeers.
  assert (Hall : forall j, supp XT j r).
  { intros j. destruct (classic (j = i)) as [->|Hne]; [exists u; split; assumption|apply Hpeers; exact Hne]. }
  pose proof (admitted_branch r Hall) as Hb.
  apply NNPP; intros HnG.
  assert (Hl : ~ wins r) by (intros Hw; apply HnG, Hw).
  destruct (Hall (c r)) as [v [[_ Hbt] Hsv]].
  exact (Hbt r Hb Hsv Hl eq_refl).
Qed.

(* exactness, case 1: a strategy that fails the menu test is defeated *)
Lemma defeat_menu i (u : strat i) : ~ menuTest i u -> ~ F G XT u.
Proof.
  intros Hnm HF. unfold menuTest in Hnm.
  apply not_all_ex_not in Hnm. destruct Hnm as [n Hnm].
  apply not_all_ex_not in Hnm. destruct Hnm as [r Hnm].
  apply imply_to_and in Hnm. destruct Hnm as [Hret Hnm].
  apply imply_to_and in Hnm. destruct Hnm as [Hsu Hnmenu].
  destruct Hsound as [_ [Hexcl _]].
  destruct (Hexcl n r Hret i (u n r) Hnmenu) as [p [Hpr [Hpi [Hpm HnW]]]].
  (* a play q after the history (n+1, p) that is consistent with u and loses *)
  assert (Hq : exists q, agree (S n) q p /\ (forall t, S n <= t -> u t q = q t i) /\ ~ G i q).
  { apply NNPP; intros Hno. apply HnW. exists u. intros q Hqp Hcons.
    apply NNPP; intros HnG. apply Hno. exists q. auto. }
  destruct Hq as [q [Hqp [Hcons HnG]]].
  assert (Hqr : agree n q r).
  { apply agree_trans with p; [apply agree_le with (S n); [lia|exact Hqp]|exact Hpr]. }
  assert (Hqn : q n = p n) by (apply Hqp; lia).
  (* u supports q *)
  assert (Hsq : supports u q).
  { intros t. destruct (le_lt_dec (S n) t) as [Hge|Hlt]; [apply Hcons; exact Hge|].
    rewrite (causal u (t:=t) (p:=q) (q:=r)); [|apply agree_le with n; [lia|exact Hqr]].
    destruct (Nat.eq_dec t n) as [->|Hne].
    - rewrite Hqn. symmetry; exact Hpi.
    - rewrite (Hsu t); [|lia]. symmetry. rewrite (Hqr t); [reflexivity|lia]. }
  (* the history (n+1, q) is not retained *)
  assert (Hretq : retained n q) by (apply retained_agree with r; [apply agree_sym; exact Hqr|exact Hret]).
  assert (Hout : forall m p', S n <= m -> agree (S n) p' q -> ~ retained m p').
  { intros m p' Hm Hp' Hr'. apply Hnmenu.
    assert (Hp'r : agree n p' r).
    { apply agree_trans with q; [apply agree_le with (S n); [lia|exact Hp']|exact Hqr]. }
    apply menu_causal with p'; [exact Hp'r|].
    replace (u n r) with (p' n i).
    - apply Hr'; lia.
    - rewrite (Hp' n); [|lia]. rewrite Hqn. exact Hpi. }
  (* peers: admitted strategies that support q *)
  assert (Hpeers : forall j, j <> i -> supp XT j q).
  { intros j Hj.
    assert (Hmj : menu T j n q (q n j)).
    { rewrite Hqn. apply menu_causal with r; [apply agree_sym; exact Hqr|apply Hpm; exact Hj]. }
    destruct (realize j n q Hretq Hmj) as [w [[Hwm Hwb] Hws]].
    (* along q every history of length at most n carries a menu action of j *)
    assert (Hlow : forall m, m <= n -> menu T j m q (q m j)).
    { intros m Hm. destruct (Nat.eq_dec m n) as [->|Hne]; [exact Hmj|apply Hretq; lia]. }
    (* if the graft supports a retained history, so does w *)
    assert (Hsame : forall m p', retained m p' -> supportsTo (graft j w q) m p' -> supportsTo w m p').
    { intros m p' Hr' Hs' t Ht. specialize (Hs' t Ht). simpl in Hs'. unfold graft_act in Hs'.
      destruct (excluded_middle_informative (agree t p' q)) as [Ha|_]; [|exact Hs'].
      destruct (le_lt_dec (S n) t) as [Hge|Hlt].
      - exfalso. apply (Hout m p'); [lia| |exact Hr']. apply agree_le with t; [exact Hge|exact Ha].
      - rewrite (causal w (t:=t) (p:=p') (q:=q) Ha). rewrite (Hws t); [exact Hs'|lia]. }
    exists (graft j w q). split; [split|].
    - intros m p' Hr' Hs'. simpl. unfold graft_act.
      destruct (excluded_middle_informative (agree m p' q)) as [Ha|_].
      + destruct (le_lt_dec (S n) m) as [Hge|Hlt].
        * exfalso. apply (Hout m p'); [exact Hge| |exact Hr']. apply agree_le with m; [exact Hge|exact Ha].
        * apply menu_causal with q; [apply agree_sym; exact Ha|apply Hlow; lia].
      + apply Hwm; [exact Hr'|apply Hsame; assumption].
    - intros p' Hb' Hs' Hl. apply Hwb; [exact Hb'| |exact Hl].
      intros t. apply (Hsame (S t) p'); [apply branch_retained; exact Hb'|apply supports_To; exact Hs'|lia].
    - intros t. simpl. unfold graft_act.
      destruct (excluded_middle_informative (agree t q q)) as [_|H]; [reflexivity|].
      exfalso; apply H, agree_refl. }
  exact (HnG (HF q Hsq Hpeers)).
Qed.

(* exactness, case 2: a strategy that fails the branch test is defeated *)
Lemma defeat_branch i (u : strat i) : ~ branchTest i u -> ~ F G XT u.
Proof.
  intros Hnb HF. unfold branchTest in Hnb.
  apply not_all_ex_not in Hnb. destruct Hnb as [r Hnb].
  apply imply_to_and in Hnb. destruct Hnb as [Hb Hnb].
  apply imply_to_and in Hnb. destruct Hnb as [Hs Hnb].
  apply imply_to_and in Hnb. destruct Hnb as [Hl Hci].
  apply NNPP in Hci.
  destruct (Hc r Hb Hl) as [HnG _]. rewrite Hci in HnG. apply HnG.
  apply (HF r Hs). intros j Hj.
  apply branch_support; [exact Hb|]. intros _ Heq. apply Hj. rewrite <- Heq. exact Hci.
Qed.

(* Theorem 23, sufficiency *)
Theorem sufficiency : agreement G XT /\ (forall i (u : strat i), R i u -> XT i u).
Proof.
  split; [|exact lists_admitted].
  intros i. split; [exists (deflt i); apply deflt_admitted|].
  intros u; split; [apply compatible|].
  intros HF. apply NNPP; intros HnX.
  destruct (classic (menuTest i u)) as [Hm|Hm].
  - destruct (classic (branchTest i u)) as [Hb|Hb].
    + apply HnX; split; assumption.
    + exact (defeat_branch i u Hb HF).
  - exact (defeat_menu i u Hm HF).
Qed.

(* Lemma 25(3) in full *)
Lemma branch_support_iff i r : branch r -> (supp XT i r <-> (~ wins r -> c r <> i)).
Proof.
  intros Hb; split.
  - intros [u [[_ Hbt] Hs]] Hl. exact (Hbt r Hb Hs Hl).
  - apply branch_support; exact Hb.
Qed.

End Sufficiency.
End Trees.

Arguments Tree [I] Act.
Arguments mkTree [I] Act _ _ _ _ _.
Arguments menu [I] [Act] T i n r a : rename.
Arguments dflt [I] [Act] T i n r : rename.
Arguments retained [I] Act T n r.
Arguments branch [I] Act T r.
Arguments Edef [I] Act T i r.
Arguments Tinst [I] Act R i r.
Arguments wins [I] [Act] G r.
Arguments W [I] Act G i n r.
Arguments sound [I] Act G R T.
Arguments Bset [I] Act G R T i r.
Arguments assignment [I] Act G R T c.
Arguments menuTest [I] Act T i u.
Arguments branchTest [I] Act G T c i u.
Arguments XT [I] Act G T c i u.
