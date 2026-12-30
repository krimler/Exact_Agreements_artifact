(* Lemma 36 for LTL formulas: replacing every output signal o by X o turns
   Mealy realizability into Moore realizability.                          *)

From Coq Require Import Arith Lia Classical FunctionalExtensionality.
Require Import Core Outcome Basics Gadget.

Section LTL.
Variable In Out : Type.                 (* input and output signals *)

Inductive ltl : Type :=
| Tru | AIn (x : In) | AOut (o : Out)
| Neg (f : ltl) | And (f g : ltl) | Nxt (f : ltl) | Unt (f g : ltl).

(* a word gives, in every round, a valuation of the inputs and of the outputs *)
Definition word : Type := nat -> (In -> Prop) * (Out -> Prop).

Fixpoint sat (w : word) (t : nat) (f : ltl) : Prop :=
  match f with
  | Tru => True
  | AIn x => fst (w t) x
  | AOut o => snd (w t) o
  | Neg f => ~ sat w t f
  | And f g => sat w t f /\ sat w t g
  | Nxt f => sat w (S t) f
  | Unt f g => exists k, sat w (t + k) g /\ forall j, j < k -> sat w (t + j) f
  end.

(* theta^+ *)
Fixpoint plus (f : ltl) : ltl :=
  match f with
  | Tru => Tru
  | AIn x => AIn x
  | AOut o => Nxt (AOut o)
  | Neg f => Neg (plus f)
  | And f g => And (plus f) (plus g)
  | Nxt f => Nxt (plus f)
  | Unt f g => Unt (plus f) (plus g)
  end.

(* read every output one round later *)
Definition shiftw (w : word) : word := fun t => (fst (w t), snd (w (S t))).

Lemma plus_shift (f : ltl) : forall w t, sat w t (plus f) <-> sat (shiftw w) t f.
Proof.
  induction f as [|x|o|f IH|f IHf g IHg|f IH|f IHf g IHg]; intros w t.
  - split; intros H; exact H.
  - split; intros H; exact H.
  - split; intros H; exact H.
  - split; intros H H'; apply H; apply (IH w t); exact H'.
  - split; intros [H1 H2]; (split; [apply (IHf w t); exact H1|apply (IHg w t); exact H2]).
  - exact (IH w (S t)).
  - split; intros [k [Hg Hf]]; exists k;
      (split; [apply (IHg w (t + k)); exact Hg|intros j Hj; apply (IHf w (t + j)); apply Hf; exact Hj]).
Qed.

Definition task_of (f : ltl) : word -> Prop := fun w => sat w 0 f.

(* Lemma 36 *)
Theorem Mealy_Moore_LTL (theta : ltl) :
  (exists g : Mealy (In -> Prop) (Out -> Prop), realizes (task_of theta) g) <->
  (exists f : Moore (In -> Prop) (Out -> Prop), realizes (task_of (plus theta)) f).
Proof.
  destruct (Mealy_to_Moore (In -> Prop) (Out -> Prop) (fun _ => False) (task_of theta)) as [H1 H2].
  split.
  - intros Hg. destruct (H1 Hg) as [f Hf]. exists f. intros u.
    apply (plus_shift theta). exact (Hf u).
  - intros [f Hf]. apply H2. exists f. intros u.
    apply (plus_shift theta (fun t => (u t, f t u)) 0). exact (Hf u).
Qed.

End LTL.
