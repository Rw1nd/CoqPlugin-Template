(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_same_constructor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4841252779da.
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
Lemma sum_eq_same_constructor :
  forall x y,
    sum_eq x y ->
    (exists a b, x = inl a /\ y = inl b /\ eqT a b) \/
    (exists a b, x = inr a /\ y = inr b /\ eqU a b).
Proof.
intros x y H.
destruct H.
- left.
  exists a, b.
  split.
  + reflexivity.
  + split.
    * reflexivity.
    * assumption.
- right.
  exists a, b.
  split.
  + reflexivity.
  + split.
    * reflexivity.
    * assumption.
Qed.

End SumEq.
End CoqLoad_4841252779da.
