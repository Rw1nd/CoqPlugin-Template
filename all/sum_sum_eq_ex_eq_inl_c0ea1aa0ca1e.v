(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_left_tag
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c0ea1aa0ca1e.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Tactics.Injection.

Definition sum_map {A B C D : Type} (f : A -> C) (g : B -> D) (x : A + B) : C + D :=
  match x with
  | inl a => inl (f a)
  | inr b => inr (g b)
  end.

Section SumEq.

Variables T U : Type.

Variables eqT : T -> T -> Prop.

Variables eqU : U -> U -> Prop.

Inductive sum_eq : T + U -> T + U -> Prop :=
  | Inl_eq : forall a b, eqT a b -> sum_eq (inl a) (inl b)
  | Inr_eq : forall a b, eqU a b -> sum_eq (inr a) (inr b).

Lemma sum_eq_left :
  forall a y,
    sum_eq (inl a) y ->
    exists b, y = inl b /\ eqT a b.
Proof.
intros a y H.
inversion H; subst.
exists b.
split.
- reflexivity.
- assumption.
Qed.


(* Extracted target lemma. *)
Lemma sum_eq_left_tag :
  forall a y,
    sum_eq (inl a) y ->
    exists b, y = inl b.
Proof.
intros a y H.
apply sum_eq_left in H.
destruct H as [b [Hy _]].
exists b.
assumption.
Qed.

End SumEq.
End CoqLoad_c0ea1aa0ca1e.
