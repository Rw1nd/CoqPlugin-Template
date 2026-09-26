(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lte_equiv_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cd478da51bd3.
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


(* Extracted target lemma. *)
Lemma lte_equiv_eq :
    forall x y : T, lte_equiv x y -> x = y.
  Proof.
    intros x y Heq.
    destruct Heq as [Hxy Hyx].
    apply lte_antisym; assumption.
  Qed.

End Antisymmetry_Facts.
End CoqLoad_cd478da51bd3.
