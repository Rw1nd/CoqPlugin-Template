(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lte_equiv_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_138ba98011ff.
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

End PreOrder_Facts.

Section Equiv_Basic_Facts.

Context {T : Type} {L : Lte T}.

End Equiv_Basic_Facts.

Section Equiv_PreOrder_Facts.

Context {T : Type} {L : Lte T} {PO : PreOrder lte}.


(* Extracted target lemma. *)
Lemma lte_equiv_refl :
    forall x : T, lte_equiv x x.
  Proof.
    intro x.
    split; apply lte_preorder_refl.
  Qed.

End Equiv_PreOrder_Facts.
End CoqLoad_138ba98011ff.
