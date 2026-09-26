(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_34_theories_Core_RelDec.v
   Target lemma: eq_dec_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_982f54ef32c4.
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

Theorem eq_dec_neq :
    forall x y : T, eq_dec x y = false -> x <> y.
  Proof.
    intros x y H.
    apply (proj1 (eq_dec_false_iff x y)).
    exact H.
  Qed.


(* Extracted target lemma. *)
Theorem eq_dec_sym :
    forall x y : T, eq_dec x y = eq_dec y x.
  Proof.
    intros x y.
    destruct (eq_dec x y) eqn:Hxy.
    - symmetry.
      apply eq_dec_complete.
      symmetry.
      apply eq_dec_sound.
      exact Hxy.
    - destruct (eq_dec y x) eqn:Hyx.
      + exfalso.
        apply (eq_dec_neq x y Hxy).
        symmetry.
        apply eq_dec_sound.
        exact Hyx.
      + reflexivity.
  Qed.

End EqDec_Properties.
End CoqLoad_982f54ef32c4.
