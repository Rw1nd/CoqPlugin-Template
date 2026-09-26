(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lt_lte_trans_preorder
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2cd7d1fbe328.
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


(* Extracted target lemma. *)
Lemma lt_lte_trans_preorder :
    forall x y z : T, lt x y -> lte y z -> lt x z.
  Proof.
    intros x y z Hxy Hyz.
    destruct Hxy as [Hxy Hnyx].
    split.
    - eapply lte_preorder_trans; eauto.
    - intro Hzx.
      apply Hnyx.
      eapply lte_preorder_trans; eauto.
  Qed.

End PreOrder_Facts.
End CoqLoad_2cd7d1fbe328.
