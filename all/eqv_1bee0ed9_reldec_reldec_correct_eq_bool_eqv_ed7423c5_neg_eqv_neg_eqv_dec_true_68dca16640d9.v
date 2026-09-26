(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_47_theories_Programming_Eqv.v
   Target lemma: neg_eqv_dec_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_68dca16640d9.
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

Lemma neg_eqv_dec_true_iff :
    forall x y : T, neg_eqv_dec x y = true <-> neg_eqv x y.
  Proof.
    intros x y.
    split; intro H.
    - unfold neg_eqv_dec in H.
      destruct (eqv_dec x y) eqn:Hdec; simpl in H.
      + discriminate H.
      + apply (proj1 (eqv_dec_false_iff x y)).
        exact Hdec.
    - unfold neg_eqv_dec.
      apply (proj2 (eqv_dec_false_iff x y)) in H.
      rewrite H.
      reflexivity.
  Qed.


(* Extracted target lemma. *)
Lemma neg_eqv_dec_true :
    forall x y : T, neg_eqv x y -> neg_eqv_dec x y = true.
  Proof.
    intros x y Hnxy.
    apply (proj2 (neg_eqv_dec_true_iff x y)).
    exact Hnxy.
  Qed.

End Eqv_Decidable_Facts.
End CoqLoad_68dca16640d9.
