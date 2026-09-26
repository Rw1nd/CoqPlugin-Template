(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lt_neq_preorder
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_07563f25b8a1.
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

Lemma lte_preorder_refl :
    forall x : T, lte x x.
  Proof.
    intro x.
    apply PreOrder_Reflexive.
  Qed.

Lemma lt_irrefl_preorder :
    forall x : T, ~ lt x x.
  Proof.
    intros x Hlt.
    apply (lt_elim_r x x Hlt).
    apply lte_preorder_refl.
  Qed.


(* Extracted target lemma. *)
Lemma lt_neq_preorder :
    forall x y : T, lt x y -> x <> y.
  Proof.
    intros x y Hlt Heq.
    subst y.
    apply (lt_irrefl_preorder x).
    exact Hlt.
  Qed.

End PreOrder_Facts.
End CoqLoad_07563f25b8a1.
