(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_34_theories_Core_RelDec.v
   Target lemma: neq_eq_dec_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fbca5ca5fb8d.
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

End RelDec_Properties.

Section EqDec_Properties.

Context {T : Type} {ED : RelDec T (@eq T)}.

Context {EDC : RelDec_Correct T (@eq T) ED}.

Theorem eq_dec_true_iff :
    forall x y : T, eq_dec x y = true <-> x = y.
  Proof.
    intros x y.
    apply rel_dec_correct.
  Qed.

Theorem eq_dec_sound :
    forall x y : T, eq_dec x y = true -> x = y.
  Proof.
    intros x y H.
    apply (proj1 (eq_dec_true_iff x y)).
    exact H.
  Qed.

Theorem eq_dec_complete :
    forall x y : T, x = y -> eq_dec x y = true.
  Proof.
    intros x y H.
    apply (proj2 (eq_dec_true_iff x y)).
    exact H.
  Qed.

Theorem eq_dec_false_iff :
    forall x y : T, eq_dec x y = false <-> x <> y.
  Proof.
    intros x y.
    split.
    - intro Hxy.
      intro Heq.
      pose proof (eq_dec_complete x y Heq) as Htrue.
      rewrite Hxy in Htrue.
      discriminate.
    - intro Hneq.
      destruct (eq_dec x y) eqn:Hxy.
      + exfalso.
        apply Hneq.
        apply eq_dec_sound.
        exact Hxy.
      + reflexivity.
  Qed.


(* Extracted target lemma. *)
Theorem neq_eq_dec_false :
    forall x y : T, x <> y -> eq_dec x y = false.
  Proof.
    intros x y H.
    apply (proj2 (eq_dec_false_iff x y)).
    exact H.
  Qed.

End EqDec_Properties.
End CoqLoad_fbca5ca5fb8d.
