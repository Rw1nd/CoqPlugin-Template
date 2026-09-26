(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_47_theories_Programming_Eqv.v
   Target lemma: neg_eqv_dec_respects_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1678035d042c.
Require Import Equivalence.

Require Import ExtLib.Core.RelDec.

Class Eqv (T : Type) := {
  eqv : T -> T -> Prop
}.

Definition neg_eqv {T : Type} `{E : Eqv T} (x y : T) : Prop :=
  ~ eqv x y.

Class EqvWF (T : Type) := {
  EqvWF_Eqv : Eqv T;
  eqvWFEquivalence : Equivalence (@eqv T EqvWF_Eqv)
}.

Global Instance eqv_from_EqvWF {T : Type} (WF : EqvWF T) : Eqv T :=
  @EqvWF_Eqv T WF.

Definition eqv_dec {T : Type} `{E : Eqv T} `{RD : @RelDec T eqv} (x y : T) : bool :=
  rel_dec x y.

Definition eqv_dec_p
  {T : Type} `{E : Eqv T} `{RD : @RelDec T eqv} `{RDC : @RelDec_Correct T eqv RD}
  (x y : T) : {eqv x y} + {~ eqv x y} :=
  rel_dec_p x y.

Definition neg_eqv_dec {T : Type} `{E : Eqv T} `{RD : @RelDec T eqv} (x y : T) : bool :=
  negb (eqv_dec x y).

Definition neg_eqv_dec_p
  {T : Type} `{E : Eqv T} `{RD : @RelDec T eqv} `{RDC : @RelDec_Correct T eqv RD}
  (x y : T) : {neg_eqv x y} + {eqv x y} :=
  match eqv_dec_p x y with
  | left Hxy => right Hxy
  | right Hnxy => left Hnxy
  end.

Section Eqv_Basic_Facts.

Context {T : Type} {E : Eqv T}.

End Eqv_Basic_Facts.

Section Eqv_Equivalence_Facts.

Context {T : Type} {E : Eqv T} {EW : Equivalence eqv}.

Lemma eqv_reflexive :
    forall x : T, eqv x x.
  Proof.
    intro x.
    pose proof EW as H.
    destruct H as [Hrefl _ _].
    apply Hrefl.
  Qed.

Lemma eqv_symmetric :
    forall x y : T, eqv x y -> eqv y x.
  Proof.
    intros x y Hxy.
    pose proof EW as H.
    destruct H as [_ Hsym _].
    apply Hsym.
    exact Hxy.
  Qed.

Lemma eqv_transitive :
    forall x y z : T, eqv x y -> eqv y z -> eqv x z.
  Proof.
    intros x y z Hxy Hyz.
    pose proof EW as H.
    destruct H as [_ _ Htrans].
    eapply Htrans.
    - exact Hxy.
    - exact Hyz.
  Qed.

Lemma eqv_transport_left :
    forall x x' y : T, eqv x x' -> eqv x y -> eqv x' y.
  Proof.
    intros x x' y Hxx' Hxy.
    eapply eqv_transitive.
    - apply eqv_symmetric.
      exact Hxx'.
    - exact Hxy.
  Qed.

Lemma eqv_transport_right :
    forall x y y' : T, eqv y y' -> eqv x y -> eqv x y'.
  Proof.
    intros x y y' Hyy' Hxy.
    eapply eqv_transitive.
    - exact Hxy.
    - exact Hyy'.
  Qed.

Lemma eqv_transport :
    forall x x' y y' : T,
      eqv x x' ->
      eqv y y' ->
      eqv x y ->
      eqv x' y'.
  Proof.
    intros x x' y y' Hxx' Hyy' Hxy.
    eapply eqv_transport_right.
    - exact Hyy'.
    - eapply eqv_transport_left.
      + exact Hxx'.
      + exact Hxy.
  Qed.

Lemma eqv_transport_back :
    forall x x' y y' : T,
      eqv x x' ->
      eqv y y' ->
      eqv x' y' ->
      eqv x y.
  Proof.
    intros x x' y y' Hxx' Hyy' Hx'y'.
    eapply eqv_transport_right.
    - apply eqv_symmetric.
      exact Hyy'.
    - eapply eqv_transport_left.
      + apply eqv_symmetric.
        exact Hxx'.
      + exact Hx'y'.
  Qed.

End Eqv_Equivalence_Facts.

Section Eqv_Decidable_Facts.

Context
    {T : Type}
    {E : Eqv T}
    {RD : @RelDec T eqv}
    {RDC : @RelDec_Correct T eqv RD}.

Lemma eqv_dec_true_iff :
    forall x y : T, eqv_dec x y = true <-> eqv x y.
  Proof.
    intros x y.
    unfold eqv_dec.
    exact (rel_dec_correct x y).
  Qed.

Lemma eqv_dec_false_iff :
    forall x y : T, eqv_dec x y = false <-> ~ eqv x y.
  Proof.
    intros x y.
    split; intro H.
    - intro Hxy.
      apply (proj2 (eqv_dec_true_iff x y)) in Hxy.
      rewrite H in Hxy.
      discriminate.
    - destruct (eqv_dec x y) eqn:Hdec.
      + exfalso.
        apply H.
        apply (proj1 (eqv_dec_true_iff x y)).
        exact Hdec.
      + reflexivity.
  Qed.

End Eqv_Decidable_Facts.

Section Eqv_Decidable_Equivalence_Facts.

Context
    {T : Type}
    {E : Eqv T}
    {EW : Equivalence eqv}
    {RD : @RelDec T eqv}
    {RDC : @RelDec_Correct T eqv RD}.

Lemma eqv_dec_respects :
    forall x x' y y' : T,
      eqv x x' ->
      eqv y y' ->
      eqv_dec x y = eqv_dec x' y'.
  Proof.
    intros x x' y y' Hxx' Hyy'.
    destruct (eqv_dec x y) eqn:Hxy;
    destruct (eqv_dec x' y') eqn:Hx'y'; try reflexivity.
    - exfalso.
      apply (proj1 (eqv_dec_false_iff x' y')) in Hx'y'.
      apply Hx'y'.
      eapply eqv_transport.
      + exact Hxx'.
      + exact Hyy'.
      + apply (proj1 (eqv_dec_true_iff x y)).
        exact Hxy.
    - exfalso.
      apply (proj1 (eqv_dec_false_iff x y)) in Hxy.
      apply Hxy.
      eapply eqv_transport_back.
      + exact Hxx'.
      + exact Hyy'.
      + apply (proj1 (eqv_dec_true_iff x' y')).
        exact Hx'y'.
  Qed.

Lemma neg_eqv_dec_respects :
    forall x x' y y' : T,
      eqv x x' ->
      eqv y y' ->
      neg_eqv_dec x y = neg_eqv_dec x' y'.
  Proof.
    intros x x' y y' Hxx' Hyy'.
    unfold neg_eqv_dec.
    rewrite (eqv_dec_respects x x' y y' Hxx' Hyy').
    reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma neg_eqv_dec_respects_right :
    forall x y y' : T,
      eqv y y' ->
      neg_eqv_dec x y = neg_eqv_dec x y'.
  Proof.
    intros x y y' Hyy'.
    eapply neg_eqv_dec_respects.
    - apply eqv_reflexive.
    - exact Hyy'.
  Qed.

End Eqv_Decidable_Equivalence_Facts.
End CoqLoad_1678035d042c.
