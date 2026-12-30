(* Machine-checked core of "Exact Strategy Agreements in Concurrent LTL Games".

   Modelling.  A play is an infinite sequence of joint actions.  A history is
   represented by a pair (t, p): the first t letters of the play p.  A strategy
   is a function of such pairs that depends only on the first t letters
   ("causal"); this is the same as a function on finite histories.  Goals are
   arbitrary sets of plays, so the results cover LTL goals in particular.     *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality.
Set Implicit Arguments.

Section Agreements.

Variable I : Type.                       (* agents                         *)
Variable Act : I -> Type.                (* actions of each agent          *)
Definition Letter := forall i : I, Act i.
Definition Play := nat -> Letter.

Definition agree (t : nat) (p q : Play) : Prop := forall k, k < t -> p k = q k.

Lemma agree_refl t p : agree t p p.
Proof. intros k _; reflexivity. Qed.
Lemma agree_sym t p q : agree t p q -> agree t q p.
Proof. intros H k Hk; symmetry; auto. Qed.
Lemma agree_trans t p q r : agree t p q -> agree t q r -> agree t p r.
Proof. intros H1 H2 k Hk; rewrite H1, H2; auto. Qed.
Lemma agree_le s t p q : s <= t -> agree t p q -> agree s p q.
Proof. intros Hs H k Hk; apply H; lia. Qed.
Lemma agree_all p q : (forall t, agree t p q) -> p = q.
Proof. intros H; extensionality k; apply (H (S k)); lia. Qed.

Record Strat (i : I) : Type := mkStrat {
  act :> nat -> Play -> Act i;
  causal : forall t p q, agree t p q -> act t p = act t q }.

Variable G : I -> Play -> Prop.          (* goals                          *)

(* u supports the play r / the first n letters of r *)
Definition supports i (u : Strat i) (r : Play) := forall t, u t r = r t i.
Definition supportsTo i (u : Strat i) (n : nat) (r : Play) :=
  forall t, t < n -> u t r = r t i.

Lemma supports_To i (u : Strat i) r n : supports u r -> supportsTo u n r.
Proof. intros H t _; apply H. Qed.
Lemma supportsTo_le i (u : Strat i) m n r : m <= n -> supportsTo u n r -> supportsTo u m r.
Proof. intros Hm H t Ht; apply H; lia. Qed.
Lemma supportsTo_agree i (u : Strat i) n p q :
  agree n p q -> supportsTo u n p -> supportsTo u n q.
Proof.
  intros Ha H t Ht. rewrite <- (Ha t Ht).
  rewrite <- (causal u (t:=t) (p:=p) (q:=q)); [apply H; exact Ht|].
  apply agree_le with n; [lia|exact Ha].
Qed.

Definition Fam := forall i, Strat i -> Prop.     (* one set of strategies per agent *)

Definition supp (X : Fam) i (r : Play) := exists u, X i u /\ supports u r.
Definition suppTo (X : Fam) i n (r : Play) := exists u, X i u /\ supportsTo u n r.

(* u belongs to F_i(X_{-i}): it achieves G_i on every play that it produces
   together with admitted peers.  By Lemma 17 of the paper (see Outcome.v) the
   plays produced by a profile are exactly the plays supported by all its
   strategies.                                                               *)
Definition F (X : Fam) i (u : Strat i) : Prop :=
  forall r, supports u r -> (forall j, j <> i -> supp X j r) -> G i r.

Definition agreement (X : Fam) : Prop :=
  forall i, (exists u, X i u) /\ (forall u, X i u <-> F X u).

Definition retainedTo (X : Fam) n (r : Play) := forall i, suppTo X i n r.
Definition retainedBranch (X : Fam) (r : Play) := forall n, retainedTo X n r.

(* ---------------------------------------------------------------------- *)
(* Least differences between two plays                                     *)

Lemma least_exists (P : nat -> Prop) :
  (exists n, P n) -> exists n, P n /\ forall m, m < n -> ~ P m.
Proof.
  intros [n Hn]. revert Hn.
  induction n as [n IH] using lt_wf_ind. intros Hn.
  destruct (classic (exists m, m < n /\ P m)) as [[m [Hm HPm]]|Hno].
  - exact (IH m Hm HPm).
  - exists n; split; [exact Hn|]. intros m Hm HPm. apply Hno; exists m; auto.
Qed.

(* k is the first round in which p differs from r *)
Definition firstDiff (p r : Play) (k : nat) := p k <> r k /\ agree k p r.

Lemma firstDiff_unique p r k k' : firstDiff p r k -> firstDiff p r k' -> k = k'.
Proof.
  intros [H1 H2] [H1' H2'].
  destruct (lt_eq_lt_dec k k') as [[Hlt|He]|Hgt]; [|exact He|].
  - exfalso; apply H1; apply H2'; exact Hlt.
  - exfalso; apply H1'; apply H2; exact Hgt.
Qed.

Lemma firstDiff_exists p r : p <> r -> exists k, firstDiff p r k.
Proof.
  intros Hne.
  destruct (least_exists (fun k => p k <> r k)) as [k [Hk Hmin]].
  - apply NNPP; intros Hno. apply Hne. extensionality k.
    apply NNPP; intros Hk; apply Hno; exists k; exact Hk.
  - exists k; split; [exact Hk|]. intros m Hm. apply NNPP; intros H. exact (Hmin m Hm H).
Qed.

Lemma not_agree_firstDiff t p r : ~ agree t p r -> exists k, k < t /\ firstDiff p r k.
Proof.
  intros Hna.
  assert (Hne : p <> r) by (intros ->; apply Hna, agree_refl).
  destruct (firstDiff_exists Hne) as [k Hk]. exists k; split; [|exact Hk].
  destruct (le_lt_dec t k) as [Hle|Hlt]; [|exact Hlt].
  exfalso; apply Hna. apply agree_le with k; [exact Hle|apply Hk].
Qed.

Lemma firstDiff_agree t p q r k :
  agree t p q -> k < t -> firstDiff p r k -> firstDiff q r k.
Proof.
  intros Ha Hk [H1 H2]; split.
  - rewrite <- (Ha k Hk); exact H1.
  - apply agree_trans with p; [apply agree_sym; apply agree_le with t; [lia|exact Ha]|exact H2].
Qed.

(* the round of the first difference, as a function (arbitrary if p = r) *)
Definition fd (p r : Play) : nat := epsilon (inhabits 0) (firstDiff p r).

Lemma fd_spec p r k : firstDiff p r k -> fd p r = k.
Proof.
  intros Hk. apply firstDiff_unique with p r; [|exact Hk].
  unfold fd. apply epsilon_spec. exists k; exact Hk.
Qed.

(* ---------------------------------------------------------------------- *)
(* Lemma 20: who is responsible for a losing retained branch               *)

Section Unique.
Variable X : Fam.
Arguments X : clear implicits.
Hypothesis HX : agreement X.
Variable r : Play.
Hypothesis Hr : retainedBranch X r.
Variable i : I.
Hypothesis Hns : ~ supp X i r.

(* witnesses s^t in X_i supporting the first t+1 letters of r *)
Lemma witnesses : exists s : nat -> Strat i, forall t, X i (s t) /\ supportsTo (s t) (S t) r.
Proof.
  apply (choice (fun t (u : Strat i) => X i u /\ supportsTo u (S t) r)).
  intros t. destruct (Hr (S t) i) as [u Hu]. exists u; exact Hu.
Qed.

Variable s : nat -> Strat i.
Hypothesis Hs : forall t, X i (s t) /\ supportsTo (s t) (S t) r.

(* the switch strategy: follow r; after the first difference, in round k,
   behave like the witness s k forever                                      *)
Definition switch_act (t : nat) (p : Play) : Act i :=
  if excluded_middle_informative (agree t p r) then r t i else s (fd p r) t p.

Lemma switch_causal t p q : agree t p q -> switch_act t p = switch_act t q.
Proof.
  intros Ha. unfold switch_act.
  destruct (excluded_middle_informative (agree t p r)) as [Hp|Hp];
  destruct (excluded_middle_informative (agree t q r)) as [Hq|Hq].
  - reflexivity.
  - exfalso; apply Hq. apply agree_trans with p; [apply agree_sym; exact Ha|exact Hp].
  - exfalso; apply Hp. apply agree_trans with q; [exact Ha|exact Hq].
  - destruct (not_agree_firstDiff Hp) as [k [Hk Hfd]].
    rewrite (fd_spec Hfd), (fd_spec (firstDiff_agree Ha Hk Hfd)).
    apply causal; exact Ha.
Qed.

Definition switch : Strat i := mkStrat switch_act switch_causal.

Lemma switch_supports : supports switch r.
Proof.
  intros t. simpl. unfold switch_act.
  destruct (excluded_middle_informative (agree t r r)) as [_|H]; [reflexivity|].
  exfalso; apply H, agree_refl.
Qed.

(* Claim in the proof of Lemma 20 *)
Lemma switch_claim p :
  supports switch p -> (forall j, j <> i -> supp X j p) -> p = r \/ G i p.
Proof.
  intros Hsp Hpeers.
  destruct (classic (p = r)) as [He|Hne]; [left; exact He|right].
  destruct (firstDiff_exists Hne) as [k Hk].
  destruct (Hs k) as [HXk Hsk].
  (* the witness s k supports p *)
  assert (Hsupp : supports (s k) p).
  { intros t. rewrite <- (Hsp t). simpl. unfold switch_act.
    destruct (excluded_middle_informative (agree t p r)) as [Ha|Ha].
    - destruct (le_lt_dec t k) as [Hle|Hlt].
      + rewrite (causal (s k) (t:=t) (p:=p) (q:=r) Ha). apply Hsk; lia.
      + exfalso. destruct Hk as [Hd _]. apply Hd. apply Ha; exact Hlt.
    - rewrite (fd_spec Hk). reflexivity. }
  destruct (HX i) as [_ Hiff]. apply (proj1 (Hiff (s k)) HXk p Hsupp Hpeers).
Qed.

Lemma responsible : ~ G i r /\ forall j, j <> i -> supp X j r.
Proof.
  destruct (HX i) as [_ Hiff].
  assert (HnX : ~ X i switch).
  { intros H. apply Hns. exists switch; split; [exact H|exact switch_supports]. }
  assert (HnF : ~ F X switch) by (intros H; apply HnX, Hiff, H).
  unfold F in HnF.
  apply not_all_ex_not in HnF. destruct HnF as [p Hp].
  apply imply_to_and in Hp. destruct Hp as [Hsp Hp].
  apply imply_to_and in Hp. destruct Hp as [Hpeers HnG].
  destruct (switch_claim Hsp Hpeers) as [He|HG]; [|contradiction].
  subst p. split; assumption.
Qed.
End Unique.

Theorem unique_responsibility (X : Fam) (r : Play) :
  agreement X -> retainedBranch X r ->
  ((forall i, supp X i r) /\ (forall i, G i r)) \/
  (exists i, ~ supp X i r /\ ~ G i r /\ forall j, j <> i -> supp X j r).
Proof.
  intros HX Hr.
  destruct (classic (forall i, supp X i r)) as [Hall|Hnot].
  - left; split; [exact Hall|]. intros i.
    destruct (Hall i) as [u [HXu Hu]]. destruct (HX i) as [_ Hiff].
    apply (proj1 (Hiff u) HXu r Hu). intros j _; apply Hall.
  - right. apply not_all_ex_not in Hnot. destruct Hnot as [i Hi]. exists i.
    destruct (witnesses Hr i) as [s Hs].
    destruct (responsible HX Hi s Hs) as [H1 H2]. auto.
Qed.

End Agreements.
