(* Lemma 17 of the paper: every profile has exactly one outcome, namely the
   unique play supported by all its strategies.  Consequently the set
   F_i(X_{-i}) used in Core.v coincides with its definition through profiles. *)

From Coq Require Import Arith Lia Classical ClassicalChoice ClassicalEpsilon
                        FunctionalExtensionality.
Require Import Core.

Section Outcome.

Variable I : Type.
Variable Act : I -> Type.
Variable G : I -> Play Act -> Prop.
Variable l0 : Letter Act.             (* action sets are nonempty *)

Local Notation play := (Play Act).
Local Notation strat := (Strat Act).
Definition profile : Type := forall i : I, strat i.

Section Out.
Variable s : profile.

Fixpoint approx (n : nat) : play :=
  match n with
  | 0 => fun _ => l0
  | S m => fun k => if k <? m then approx m k else (fun j => s j m (approx m))
  end.

Definition out : play := fun k => approx (S k) k.

Lemma approx_out n : agree n (approx n) out.
Proof.
  induction n as [|m IH]; intros k Hk; [lia|].
  simpl. destruct (k <? m) eqn:E.
  - apply Nat.ltb_lt in E. apply IH; exact E.
  - apply Nat.ltb_ge in E. assert (k = m) by lia. subst k.
    unfold out. simpl. rewrite Nat.ltb_irrefl. reflexivity.
Qed.

Lemma out_step k j : out k j = s j k out.
Proof.
  unfold out at 1. simpl. rewrite Nat.ltb_irrefl.
  apply causal. apply approx_out.
Qed.

Lemma out_supports j : supports (s j) out.
Proof. intros t. symmetry. apply out_step. Qed.

Lemma out_unique r : (forall j, supports (s j) r) -> r = out.
Proof.
  intros H. apply agree_all. intros t. induction t as [|t IH]; intros k Hk; [lia|].
  destruct (Nat.eq_dec k t) as [->|Hne]; [|apply IH; lia].
  extensionality j. rewrite <- (H j t). rewrite out_step. apply causal; exact IH.
Qed.
End Out.

(* F_i(X_{-i}) as defined in the paper, through profiles and outcomes *)
Definition Fprof (X : Fam Act) (i : I) (u : strat i) : Prop :=
  forall s : profile, s i = u -> (forall j, j <> i -> X j (s j)) -> G i (out s).

Theorem F_profiles (X : Fam Act) (i : I) (u : strat i) : F G X u <-> Fprof X i u.
Proof.
  split.
  - intros HF s Hi Hp. apply HF.
    + rewrite <- Hi. apply out_supports.
    + intros j Hj. exists (s j); split; [apply Hp; exact Hj|apply out_supports].
  - intros HP r Hs Hpeers.
    pose (s := fun j : I =>
      match excluded_middle_informative (j = i) with
      | left e => eq_rect_r strat u e
      | right ne => proj1_sig (constructive_indefinite_description _ (Hpeers j ne))
      end).
    assert (Hsi : s i = u).
    { unfold s. destruct (excluded_middle_informative (i = i)) as [e|ne]; [|contradiction].
      assert (He : e = eq_refl) by apply proof_irrelevance. rewrite He. reflexivity. }
    assert (Hall : forall j, supports (s j) r).
    { intros j. unfold s. destruct (excluded_middle_informative (j = i)) as [e|ne].
      - subst j. exact Hs.
      - exact (proj2 (proj2_sig (constructive_indefinite_description _ (Hpeers j ne)))). }
    rewrite (out_unique s r Hall). apply HP; [exact Hsi|].
    intros j Hj. unfold s. destruct (excluded_middle_informative (j = i)) as [e|ne]; [contradiction|].
    exact (proj1 (proj2_sig (constructive_indefinite_description _ (Hpeers j ne)))).
Qed.

End Outcome.
