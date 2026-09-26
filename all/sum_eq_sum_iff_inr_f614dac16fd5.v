(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_inr_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f614dac16fd5.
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

Lemma sum_eq_inr_inv :
  forall a b,
    sum_eq (inr a) (inr b) ->
    eqU a b.
Proof.
intros a b H.
inversion H; subst.
assumption.
Qed.


(* Extracted target lemma. *)
Lemma sum_eq_inr_iff :
  forall a b,
    sum_eq (inr a) (inr b) <-> eqU a b.
Proof.
intros a b.
split.
- apply sum_eq_inr_inv.
- intro H.
  apply Inr_eq.
  assumption.
Qed.

End SumEq.
End CoqLoad_f614dac16fd5.
