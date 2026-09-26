(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lte_equiv_not_lt_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_61252005bb68.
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

Lemma lte_equiv_left :
    forall x y : T, lte_equiv x y -> lte x y.
  Proof.
    intros x y Heq.
    destruct Heq as [Hxy _].
    exact Hxy.
  Qed.


(* Extracted target lemma. *)
Lemma lte_equiv_not_lt_r :
    forall x y : T, lte_equiv x y -> ~ lt y x.
  Proof.
    intros x y Heq Hlt.
    apply (lt_elim_r y x Hlt).
    exact (lte_equiv_left x y Heq).
  Qed.

End Equiv_Basic_Facts.
End CoqLoad_61252005bb68.
