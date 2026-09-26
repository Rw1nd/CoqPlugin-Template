(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_transitive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce4f08f696cf.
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

End SumEq.
End CoqLoad_ce4f08f696cf.
