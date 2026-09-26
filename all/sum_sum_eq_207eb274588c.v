(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_match_respect2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_207eb274588c.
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
Lemma sum_eq_match_respect2 :
  forall (V : Type) (R : V -> V -> Prop)
         (f1 f2 : T -> V) (g1 g2 : U -> V),
    (forall a b, eqT a b -> R (f1 a) (f2 b)) ->
    (forall a b, eqU a b -> R (g1 a) (g2 b)) ->
    forall x y,
      sum_eq x y ->
      R (match x with inl a => f1 a | inr b => g1 b end)
        (match y with inl a => f2 a | inr b => g2 b end).
Proof.
intros V R f1 f2 g1 g2 Hf Hg x y Hxy.
destruct Hxy.
- simpl.
  apply Hf.
  assumption.
- simpl.
  apply Hg.
  assumption.
Qed.

End SumEq.
End CoqLoad_207eb274588c.
