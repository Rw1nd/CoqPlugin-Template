(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: SearchTree_elements_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_02a49467c443.
From Stdlib Require Import String.

From VFA Require Import Perm.

From VFA Require Import Maps.

From VFA Require Import SearchTree.

From VFA Require Import ADT.

Import ADT.FunTableExamples.StringFunTable.

Import ADT.StringListsTableExamples.StringListsTable.

Import StringTreeETableExample.StringTreeETable.

Import OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.

Import NicelyEncapsulatedExample.StringTreeETableEncapsulated.


(* Extracted target lemma. *)
Lemma SearchTree_elements_empty :
  forall (A : Type),
    SearchTree.elements (@SearchTree.empty_tree A) = nil.
Proof.
  intros A.
  unfold SearchTree.empty_tree.
  simpl.
  reflexivity.
Qed.

End CoqLoad_02a49467c443.
