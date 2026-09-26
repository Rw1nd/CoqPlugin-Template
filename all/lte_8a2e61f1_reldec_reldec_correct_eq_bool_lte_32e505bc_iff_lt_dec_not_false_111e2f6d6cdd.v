(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_19_theories_Programming_Le.v
   Target lemma: lt_dec_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_111e2f6d6cdd.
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

End Antisymmetry_Facts.

Section Lte_Decidable_Facts.

Context {T : Type} {L : Lte T}.

Context {RD : RelDec lte} {RDC : RelDec_Correct RD}.

End Lte_Decidable_Facts.

Section Lt_Decidable_Facts.

Context {T : Type} {L : Lte T}.

Context {RDlte : RelDec lte} {RDC_lte : RelDec_Correct RDlte}.

Context {RDlt : RelDec lt} {RDC_lt : RelDec_Correct RDlt}.

Lemma lt_dec_true_iff :
    forall x y : T, lt_dec x y = true <-> lte x y.
  Proof.
    intros x y.
    unfold lt_dec.
    apply (RDC_lte.(rel_dec_correct) x y).
  Qed.


(* Extracted target lemma. *)
Lemma lt_dec_false_iff :
    forall x y : T, lt_dec x y = false <-> ~ lte x y.
  Proof.
    intros x y.
    destruct (lt_dec x y) eqn:Hdec.
    - split; intro H.
      + discriminate.
      + exfalso.
        apply H.
        apply (proj1 (lt_dec_true_iff x y)).
        exact Hdec.
    - split; intro H.
      + intro Hxy.
        apply (proj2 (lt_dec_true_iff x y)) in Hxy.
        rewrite Hxy in Hdec.
        discriminate.
      + reflexivity.
  Qed.

End Lt_Decidable_Facts.
End CoqLoad_111e2f6d6cdd.
