(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lte_wf_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c131c706cf11.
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


(* Extracted target lemma. *)
Lemma lte_wf_refl :
    forall x : T, lte x x.
  Proof.
    intro x.
    apply PreOrder_Reflexive.
  Qed.

End LteWF_Facts.
End CoqLoad_c131c706cf11.
