(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lte_equiv_not_lt_l
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_177b7a3c4af2.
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

Lemma lte_equiv_right :
    forall x y : T, lte_equiv x y -> lte y x.
  Proof.
    intros x y Heq.
    destruct Heq as [_ Hyx].
    exact Hyx.
  Qed.


(* Extracted target lemma. *)
Lemma lte_equiv_not_lt_l :
    forall x y : T, lte_equiv x y -> ~ lt x y.
  Proof.
    intros x y Heq Hlt.
    apply (lt_elim_r x y Hlt).
    exact (lte_equiv_right x y Heq).
  Qed.

End Equiv_Basic_Facts.
End CoqLoad_177b7a3c4af2.
