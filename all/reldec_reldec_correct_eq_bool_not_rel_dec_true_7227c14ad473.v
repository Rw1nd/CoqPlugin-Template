(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_34_theories_Core_RelDec.v
   Target lemma: not_R_implies_rel_dec_not_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7227c14ad473.
Require Import Coq.Bool.Bool.

Require Import Coq.Classes.RelationClasses.

Require Coq.Setoids.Setoid.

Class RelDec (T : Type) (equ : T -> T -> Prop) : Type :=
{
  rel_dec : T -> T -> bool
}.

Class RelDec_Correct (T : Type) (equ : T -> T -> Prop) (ED : RelDec T equ) : Prop :=
{
  rel_dec_correct : forall x y : T, rel_dec x y = true <-> equ x y
}.

Definition RelDec_from_dec
  {T : Type} {R : T -> T -> Prop}
  (f : forall a b : T, {R a b} + {~ R a b}) : RelDec T R :=
{|
  rel_dec :=
    fun a b =>
      match f a b with
      | left _ => true
      | right _ => false
      end
|}.

Definition eq_dec {T : Type} {ED : RelDec T (@eq T)} := rel_dec.

Section RelDec_Properties.

Context {T : Type} {R : T -> T -> Prop} {ED : RelDec T R}.

Context {EDC : RelDec_Correct T R ED}.

Theorem rel_dec_true_iff :
    forall x y : T, rel_dec x y = true <-> R x y.
  Proof.
    intros x y.
    apply rel_dec_correct.
  Qed.

Theorem rel_dec_sound :
    forall x y : T, rel_dec x y = true -> R x y.
  Proof.
    intros x y H.
    apply (proj1 (rel_dec_true_iff x y)).
    exact H.
  Qed.


(* Extracted target lemma. *)
Theorem not_R_implies_rel_dec_not_true :
    forall x y : T, ~ R x y -> rel_dec x y <> true.
  Proof.
    intros x y Hnot Htrue.
    apply Hnot.
    apply rel_dec_sound.
    exact Htrue.
  Qed.

End RelDec_Properties.
End CoqLoad_7227c14ad473.
