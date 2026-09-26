(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_of_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_17d8a1488b73.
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
Lemma sum_eq_of_eq :
  (forall a b, a = b -> eqT a b) ->
  (forall a b, a = b -> eqU a b) ->
  forall x y,
    x = y ->
    sum_eq x y.
Proof.
intros HT HU x y Hxy.
destruct Hxy.
destruct x as [a|b].
- apply Inl_eq.
  apply HT.
  reflexivity.
- apply Inr_eq.
  apply HU.
  reflexivity.
Qed.

End SumEq.
End CoqLoad_17d8a1488b73.
