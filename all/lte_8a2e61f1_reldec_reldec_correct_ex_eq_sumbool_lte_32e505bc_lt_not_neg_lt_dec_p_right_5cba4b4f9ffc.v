(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: neg_lt_dec_p_complete_pos
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5cba4b4f9ffc.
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

End Lte_Decidable_Facts.

Section Lt_Decidable_Facts.

Context {T : Type} {L : Lte T}.

Context {RDlte : RelDec lte} {RDC_lte : RelDec_Correct RDlte}.

Context {RDlt : RelDec lt} {RDC_lt : RelDec_Correct RDlt}.


(* Extracted target lemma. *)
Lemma neg_lt_dec_p_complete_pos :
    forall x y : T,
      lt x y ->
      exists H : lt x y, neg_lt_dec_p x y = right H.
  Proof.
    intros x y Hxy.
    destruct (neg_lt_dec_p x y) as [H|H].
    - contradiction.
    - exists H. reflexivity.
  Qed.

End Lt_Decidable_Facts.
End CoqLoad_5cba4b4f9ffc.
