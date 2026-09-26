(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_eq_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7039ce3a4c76.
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
Theorem sum_eq_eq_iff :
  forall x y,
    sum_eq x y <-> sum_eq x y.
Proof.
intros x y.
split; intro Hxy; assumption.
Qed.

End SumEq.
End CoqLoad_7039ce3a4c76.
