(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1de92387f885.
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
Lemma sum_eq_map :
  forall (f : T -> T) (g : U -> U),
    (forall a b, eqT a b -> eqT (f a) (f b)) ->
    (forall a b, eqU a b -> eqU (g a) (g b)) ->
    forall x y,
      sum_eq x y ->
      sum_eq (sum_map f g x) (sum_map f g y).
Proof.
intros f g Hf Hg x y Hxy.
destruct Hxy.
- simpl.
  apply Inl_eq.
  apply Hf.
  assumption.
- simpl.
  apply Inr_eq.
  apply Hg.
  assumption.
Qed.

End SumEq.
End CoqLoad_1de92387f885.
