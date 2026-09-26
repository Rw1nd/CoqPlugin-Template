(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_34_theories_Core_RelDec.v
   Target lemma: rel_dec_respects
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_edd1a49d9d58.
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

Theorem rel_dec_false_intro :
    forall x y : T, ~ R x y -> rel_dec x y = false.
  Proof.
    intros x y H.
    apply (proj2 (rel_dec_false_iff x y)).
    exact H.
  Qed.

Theorem rel_dec_equiv_transfer :
    Equivalence R ->
    forall x x' y y' : T, R x x' -> R y y' -> (R x y <-> R x' y').
  Proof.
    intros Heqv x x' y y' Hxx' Hyy'.
    destruct Heqv as [_ Hsym Htrans].
    split.
    - intro Hxy.
      eapply Htrans.
      + eapply Htrans.
        * apply Hsym.
          exact Hxx'.
        * exact Hxy.
      + exact Hyy'.
    - intro Hx'y'.
      eapply Htrans.
      + eapply Htrans.
        * exact Hxx'.
        * exact Hx'y'.
      + apply Hsym.
        exact Hyy'.
  Qed.


(* Extracted target lemma. *)
Theorem rel_dec_respects :
    Equivalence R ->
    forall x x' y y' : T, R x x' -> R y y' -> rel_dec x y = rel_dec x' y'.
  Proof.
    intros Heqv x x' y y' Hxx' Hyy'.
    destruct (rel_dec x y) eqn:Hxy.
    - symmetry.
      apply rel_dec_complete.
      apply (proj1 (rel_dec_equiv_transfer Heqv x x' y y' Hxx' Hyy')).
      apply rel_dec_sound.
      exact Hxy.
    - symmetry.
      apply rel_dec_false_intro.
      intro Hx'y'.
      apply (rel_dec_false_elim x y Hxy).
      apply (proj2 (rel_dec_equiv_transfer Heqv x x' y y' Hxx' Hyy')).
      exact Hx'y'.
  Qed.

End RelDec_Properties.
End CoqLoad_edd1a49d9d58.
