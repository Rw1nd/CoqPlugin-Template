(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_47_theories_Programming_Eqv.v
   Target lemma: neg_eqv_dec_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_87603a2e543d.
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

Lemma eqv_dec_sym :
    forall x y : T, eqv_dec x y = eqv_dec y x.
  Proof.
    intros x y.
    destruct (eqv_dec x y) eqn:Hxy;
    destruct (eqv_dec y x) eqn:Hyx; try reflexivity.
    - exfalso.
      apply (proj1 (eqv_dec_false_iff y x)) in Hyx.
      apply Hyx.
      apply eqv_symmetric.
      apply (proj1 (eqv_dec_true_iff x y)).
      exact Hxy.
    - exfalso.
      apply (proj1 (eqv_dec_false_iff x y)) in Hxy.
      apply Hxy.
      apply eqv_symmetric.
      apply (proj1 (eqv_dec_true_iff y x)).
      exact Hyx.
  Qed.


(* Extracted target lemma. *)
Lemma neg_eqv_dec_sym :
    forall x y : T, neg_eqv_dec x y = neg_eqv_dec y x.
  Proof.
    intros x y.
    unfold neg_eqv_dec.
    rewrite eqv_dec_sym.
    reflexivity.
  Qed.

End Eqv_Decidable_Equivalence_Facts.
End CoqLoad_87603a2e543d.
