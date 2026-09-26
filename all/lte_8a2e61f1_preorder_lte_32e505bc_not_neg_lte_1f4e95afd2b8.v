(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: neg_lte_irrefl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1f4e95afd2b8.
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

Lemma lte_preorder_refl :
    forall x : T, lte x x.
  Proof.
    intro x.
    apply PreOrder_Reflexive.
  Qed.


(* Extracted target lemma. *)
Lemma neg_lte_irrefl :
    forall x : T, ~ neg_lte x x.
  Proof.
    intros x H.
    apply H.
    apply lte_preorder_refl.
  Qed.

End PreOrder_Facts.
End CoqLoad_1f4e95afd2b8.
