(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_47_theories_Programming_Eqv.v
   Target lemma: eqv_rewrite
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ccfc245c8653.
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


(* Extracted target lemma. *)
Lemma eqv_rewrite :
    forall x x' y y' : T,
      eqv x x' ->
      eqv y y' ->
      (eqv x y <-> eqv x' y').
  Proof.
    intros x x' y y' Hxx' Hyy'.
    split; intro Hxy.
    - eapply eqv_transport.
      + exact Hxx'.
      + exact Hyy'.
      + exact Hxy.
    - eapply eqv_transport_back.
      + exact Hxx'.
      + exact Hyy'.
      + exact Hxy.
  Qed.

End Eqv_Equivalence_Facts.
End CoqLoad_ccfc245c8653.
