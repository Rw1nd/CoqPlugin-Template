(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: total_neg_lt_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eac5c3950eeb.
Require Import Coq.Bool.Bool.

Require Import Equivalence.

Require Import ExtLib.Core.RelDec.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Programming.Le.

Definition lte_equiv {T : Type} {L : Lte T} (x y : T) : Prop :=
  lte x y /\ lte y x.

Section Basic_Order_Facts.

Context {T : Type} {L : Lte T}.

Lemma lt_elim_r :
    forall x y : T, lt x y -> ~ lte y x.
  Proof.
    intros x y Hlt.
    destruct Hlt as [_ Hyx].
    exact Hyx.
  Qed.

End Basic_Order_Facts.

Section LteWF_Facts.

Context {T : Type} {WF : LteWF T}.

End LteWF_Facts.

Section PreOrder_Facts.

Context {T : Type} {L : Lte T} {PO : PreOrder lte}.

End PreOrder_Facts.

Section Equiv_Basic_Facts.

Context {T : Type} {L : Lte T}.

End Equiv_Basic_Facts.

Section Equiv_PreOrder_Facts.

Context {T : Type} {L : Lte T} {PO : PreOrder lte}.

End Equiv_PreOrder_Facts.

Section Antisymmetry_Facts.

Context {T : Type} {L : Lte T}.

Hypothesis lte_antisym : forall x y : T, lte x y -> lte y x -> x = y.

End Antisymmetry_Facts.

Section Lte_Decidable_Facts.

Context {T : Type} {L : Lte T}.

Context {RD : RelDec lte} {RDC : RelDec_Correct RD}.

End Lte_Decidable_Facts.

Section Lt_Decidable_Facts.

Context {T : Type} {L : Lte T}.

Context {RDlte : RelDec lte} {RDC_lte : RelDec_Correct RDlte}.

Context {RDlt : RelDec lt} {RDC_lt : RelDec_Correct RDlt}.

End Lt_Decidable_Facts.

Section Totality_Facts.

Context {T : Type} {L : Lte T}.

Hypothesis lte_total : forall x y : T, lte x y \/ lte y x.

End Totality_Facts.

Section Decidable_Totality_Facts.

Context {T : Type} {L : Lte T}.

Context {RD : RelDec lte} {RDC : RelDec_Correct RD}.

Hypothesis lte_total : forall x y : T, lte x y \/ lte y x.

Lemma total_neg_lt_implies_reverse_lte :
    forall x y : T, neg_lt x y -> lte y x.
  Proof.
    intros x y Hnlt.
    destruct (lte_dec_p y x) as [Hyx|Hnyx].
    - exact Hyx.
    - exfalso.
      apply Hnlt.
      split.
      + destruct (lte_total x y) as [Hxy|Hyx].
        * exact Hxy.
        * contradiction.
      + exact Hnyx.
  Qed.


(* Extracted target lemma. *)
Lemma total_neg_lt_iff :
    forall x y : T, neg_lt x y <-> lte y x.
  Proof.
    intros x y.
    split.
    - apply total_neg_lt_implies_reverse_lte.
    - intros Hyx Hlt.
      apply (lt_elim_r x y Hlt).
      exact Hyx.
  Qed.

End Decidable_Totality_Facts.
End CoqLoad_eac5c3950eeb.
