(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_predicate_respect
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_647a22b9fa02.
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
Lemma sum_eq_predicate_respect :
  forall (PT : T -> Prop) (PU : U -> Prop),
    (forall a b, eqT a b -> PT a -> PT b) ->
    (forall a b, eqU a b -> PU a -> PU b) ->
    forall x y,
      sum_eq x y ->
      (match x with inl a => PT a | inr b => PU b end) ->
      (match y with inl a => PT a | inr b => PU b end).
Proof.
intros PT PU HT HU x y Hxy Hx.
destruct Hxy.
- simpl in *.
  eapply HT.
  + exact H.
  + exact Hx.
- simpl in *.
  eapply HU.
  + exact H.
  + exact Hx.
Qed.

End SumEq.
End CoqLoad_647a22b9fa02.
