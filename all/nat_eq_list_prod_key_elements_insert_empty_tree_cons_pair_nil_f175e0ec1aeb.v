(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: SearchTree_elements_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f175e0ec1aeb.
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
Lemma SearchTree_elements_insert_empty :
  forall (A : Type) (k : nat) (v : A),
    SearchTree.elements (SearchTree.insert k v (@SearchTree.empty_tree A)) =
    (k, v) :: nil.
Proof.
  intros A k v.
  unfold SearchTree.empty_tree.
  simpl.
  reflexivity.
Qed.

End CoqLoad_f175e0ec1aeb.
