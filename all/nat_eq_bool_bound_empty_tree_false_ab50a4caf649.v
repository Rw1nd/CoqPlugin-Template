(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: SearchTree_bound_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ab50a4caf649.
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
Lemma SearchTree_bound_empty :
  forall (A : Type) (k : nat),
    SearchTree.bound k (@SearchTree.empty_tree A) = false.
Proof.
  intros A k.
  unfold SearchTree.empty_tree.
  simpl.
  reflexivity.
Qed.

End CoqLoad_ab50a4caf649.
