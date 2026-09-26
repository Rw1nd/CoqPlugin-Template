(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_47_theories_Programming_Eqv.v
   Target lemma: eqv_dec_p_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6c079368b008.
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


(* Extracted target lemma. *)
Lemma eqv_dec_p_elim :
    forall (x y : T) (P : Prop),
      (eqv x y -> P) ->
      (neg_eqv x y -> P) ->
      P.
  Proof.
    intros x y P Heq Hneq.
    destruct (eqv_dec_p x y) as [Hxy | Hnxy].
    - apply Heq.
      exact Hxy.
    - apply Hneq.
      exact Hnxy.
  Qed.

End Eqv_Decidable_Facts.
End CoqLoad_6c079368b008.
