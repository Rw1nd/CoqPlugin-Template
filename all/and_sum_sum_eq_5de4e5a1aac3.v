(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_equivalence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5de4e5a1aac3.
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

Lemma sum_eq_reflexive :
  (forall a, eqT a a) ->
  (forall b, eqU b b) ->
  forall x,
    sum_eq x x.
Proof.
intros HT HU x.
destruct x as [a|b].
- apply Inl_eq.
  apply HT.
- apply Inr_eq.
  apply HU.
Qed.

Lemma sum_eq_symmetric :
  (forall a b, eqT a b -> eqT b a) ->
  (forall a b, eqU a b -> eqU b a) ->
  forall x y,
    sum_eq x y ->
    sum_eq y x.
Proof.
intros HT HU x y Hxy.
destruct Hxy.
- apply Inl_eq.
  apply HT.
  assumption.
- apply Inr_eq.
  apply HU.
  assumption.
Qed.

Lemma sum_eq_transitive :
  (forall a b c, eqT a b -> eqT b c -> eqT a c) ->
  (forall a b c, eqU a b -> eqU b c -> eqU a c) ->
  forall x y z,
    sum_eq x y ->
    sum_eq y z ->
    sum_eq x z.
Proof.
intros HT HU x y z Hxy Hyz.
destruct Hxy.
- inversion Hyz; subst.
  apply Inl_eq.
  eapply HT.
  + exact H.
  + assumption.
- inversion Hyz; subst.
  apply Inr_eq.
  eapply HU.
  + exact H.
  + assumption.
Qed.


(* Extracted target lemma. *)
Theorem sum_eq_equivalence :
  (forall a, eqT a a) ->
  (forall b, eqU b b) ->
  (forall a b, eqT a b -> eqT b a) ->
  (forall a b, eqU a b -> eqU b a) ->
  (forall a b c, eqT a b -> eqT b c -> eqT a c) ->
  (forall a b c, eqU a b -> eqU b c -> eqU a c) ->
  (forall x, sum_eq x x) /\
  (forall x y, sum_eq x y -> sum_eq y x) /\
  (forall x y z, sum_eq x y -> sum_eq y z -> sum_eq x z).
Proof.
intros HTrefl HUrefl HTsym HUsym HTtrans HUtrans.
split.
- apply sum_eq_reflexive; assumption.
- split.
  + apply sum_eq_symmetric; assumption.
  + apply sum_eq_transitive; assumption.
Qed.

End SumEq.
End CoqLoad_5de4e5a1aac3.
