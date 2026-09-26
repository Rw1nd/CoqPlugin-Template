(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_84_theories_Data_Sum.v
   Target lemma: sum_eq_dec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_333a1ecc316c.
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

Lemma sum_eq_inl_inv :
  forall a b,
    sum_eq (inl a) (inl b) ->
    eqT a b.
Proof.
intros a b H.
inversion H; subst.
assumption.
Qed.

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
Lemma sum_eq_dec :
  (forall a b, {eqT a b} + {~ eqT a b}) ->
  (forall a b, {eqU a b} + {~ eqU a b}) ->
  forall x y,
    {sum_eq x y} + {~ sum_eq x y}.
Proof.
intros decT decU x y.
destruct x as [a|b]; destruct y as [a'|b'].
- destruct (decT a a') as [Haa'|Haa'].
  + left.
    apply Inl_eq.
    exact Haa'.
  + right.
    intro Hxy.
    apply Haa'.
    apply sum_eq_inl_inv in Hxy.
    exact Hxy.
- right.
  intro Hxy.
  inversion Hxy.
- right.
  intro Hxy.
  inversion Hxy.
- destruct (decU b b') as [Hbb'|Hbb'].
  + left.
    apply Inr_eq.
    exact Hbb'.
  + right.
    intro Hxy.
    apply Hbb'.
    apply sum_eq_inr_inv in Hxy.
    exact Hxy.
Qed.

End SumEq.
End CoqLoad_333a1ecc316c.
