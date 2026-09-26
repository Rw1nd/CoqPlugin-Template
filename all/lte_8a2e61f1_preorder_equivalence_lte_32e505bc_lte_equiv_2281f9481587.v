(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lte_equiv_equivalence
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2281f9481587.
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
Lemma lte_equiv_equivalence :
    Equivalence lte_equiv.
  Proof.
    refine (Build_Equivalence (A := T) lte_equiv _ _ _).
    - (* Reflexive *)
      intros x.
      unfold lte_equiv.
      split; apply lte_preorder_refl.
    - (* Symmetric *)
      intros x y Hxy.
      unfold lte_equiv in Hxy |- *.
      destruct Hxy as [Hxy Hyx].
      split; assumption.
    - (* Transitive *)
      intros x y z Hxy Hyz.
      unfold lte_equiv in Hxy, Hyz |- *.
      destruct Hxy as [Hxy Hyx].
      destruct Hyz as [Hyz Hzy].
      split.
      + eapply lte_preorder_trans; eauto.
      + eapply lte_preorder_trans; eauto.
  Qed.

End Equiv_PreOrder_Facts.
End CoqLoad_2281f9481587.
