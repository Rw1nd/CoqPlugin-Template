(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9dc00029f202.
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


(* Extracted target lemma. *)
Lemma sum_eq_right :
  forall a y,
    sum_eq (inr a) y ->
    exists b, y = inr b /\ eqU a b.
Proof.
intros a y H.
inversion H; subst.
exists b.
split.
- reflexivity.
- assumption.
Qed.

End SumEq.
End CoqLoad_9dc00029f202.
