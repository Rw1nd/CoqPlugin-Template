(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: neg_lte_dec_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_10030148fa6f.
Require Import Coq.Bool.Bool.

Require Import Equivalence.

Require Import ExtLib.Core.RelDec.

Require Import Coq.Classes.RelationClasses.

Require Import ExtLib.Programming.Le.

Definition lte_equiv {T : Type} {L : Lte T} (x y : T) : Prop :=
  lte x y /\ lte y x.

Section Basic_Order_Facts.

Context {T : Type} {L : Lte T}.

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

Lemma lte_dec_true_iff :
    forall x y : T, lte_dec x y = true <-> lte x y.
  Proof.
    intros x y.
    unfold lte_dec.
    apply rel_dec_correct.
  Qed.


(* Extracted target lemma. *)
Lemma neg_lte_dec_false_iff :
    forall x y : T, neg_lte_dec x y = false <-> lte x y.
  Proof.
    intros x y.
    unfold neg_lte_dec.
    rewrite negb_false_iff.
    apply lte_dec_true_iff.
  Qed.

End Lte_Decidable_Facts.
End CoqLoad_10030148fa6f.
