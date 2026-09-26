(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_34_theories_Core_RelDec.v
   Target lemma: neg_rel_dec_p
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3c96b9b5e98a.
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

Theorem rel_dec_complete :
    forall x y : T, R x y -> rel_dec x y = true.
  Proof.
    intros x y H.
    apply (proj2 (rel_dec_true_iff x y)).
    exact H.
  Qed.

Theorem neg_rel_dec_correct :
    forall x y : T, ~ R x y <-> rel_dec x y = false.
  Proof.
    intros x y.
    split.
    - intro H.
      destruct (rel_dec x y) eqn:Hdec.
      + exfalso.
        apply H.
        apply rel_dec_sound.
        exact Hdec.
      + reflexivity.
    - intro Hdec.
      intro Hrel.
      pose proof (rel_dec_complete x y Hrel) as Htrue.
      rewrite Hdec in Htrue.
      discriminate.
  Qed.

Theorem rel_dec_false_iff :
    forall x y : T, rel_dec x y = false <-> ~ R x y.
  Proof.
    intros x y.
    split.
    - intro H.
      apply (proj2 (neg_rel_dec_correct x y)).
      exact H.
    - intro H.
      apply (proj1 (neg_rel_dec_correct x y)).
      exact H.
  Qed.

Theorem rel_dec_false_elim :
    forall x y : T, rel_dec x y = false -> ~ R x y.
  Proof.
    intros x y H.
    apply (proj1 (rel_dec_false_iff x y)).
    exact H.
  Qed.

Theorem rel_dec_p :
    forall x y : T, {R x y} + {~ R x y}.
  Proof.
    intros x y.
    destruct (rel_dec x y) eqn:Hdec.
    - left.
      apply rel_dec_sound.
      exact Hdec.
    - right.
      apply rel_dec_false_elim.
      exact Hdec.
  Qed.


(* Extracted target lemma. *)
Theorem neg_rel_dec_p :
    forall x y : T, {~ R x y} + {R x y}.
  Proof.
    intros x y.
    destruct (rel_dec_p x y) as [H | H].
    - right. exact H.
    - left. exact H.
  Qed.

End RelDec_Properties.
End CoqLoad_3c96b9b5e98a.
