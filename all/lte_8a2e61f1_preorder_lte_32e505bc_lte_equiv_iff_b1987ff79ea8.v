(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lte_equiv_lte_compat
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b1987ff79ea8.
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

Lemma lte_preorder_trans :
    forall x y z : T, lte x y -> lte y z -> lte x z.
  Proof.
    intros x y z Hxy Hyz.
    eapply PreOrder_Transitive; eauto.
  Qed.

End PreOrder_Facts.

Section Equiv_Basic_Facts.

Context {T : Type} {L : Lte T}.

End Equiv_Basic_Facts.

Section Equiv_PreOrder_Facts.

Context {T : Type} {L : Lte T} {PO : PreOrder lte}.


(* Extracted target lemma. *)
Lemma lte_equiv_lte_compat :
    forall x x' y y' : T,
      lte_equiv x x' ->
      lte_equiv y y' ->
      (lte x y <-> lte x' y').
  Proof.
    intros x x' y y' Hxx' Hyy'.
    destruct Hxx' as [Hx_x' Hx'x].
    destruct Hyy' as [Hy_y' Hy'y].
    split; intro Hxy'.
    - (* lte x y -> lte x' y' *)
      eapply lte_preorder_trans.
      + exact Hx'x.
      + eapply lte_preorder_trans.
        * exact Hxy'.
        * exact Hy_y'.
    - (* lte x' y' -> lte x y *)
      eapply lte_preorder_trans.
      + exact Hx_x'.
      + eapply lte_preorder_trans.
        * exact Hxy'.
        * exact Hy'y.
  Qed.

End Equiv_PreOrder_Facts.
End CoqLoad_b1987ff79ea8.
