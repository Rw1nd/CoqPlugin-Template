(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETable_bound_false_get_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b663f0aa9e00.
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

Lemma SearchTree_bound_false_lookup_default :
  forall (A : Type) (d : A) (k : nat) (t : tree A),
    SearchTree.bound k t = false ->
    SearchTree.lookup d k t = d.
Admitted.

Definition StringListsTable_elements
  (t : ADT.StringListsTableExamples.StringListsTable.table) :
  list (nat * ADT.StringListsTableExamples.StringListsTable.V) :=
  t.


(* Extracted target lemma. *)
Theorem StringTreeETable_bound_false_get_default :
  forall (k : nat) (t : ADT.StringTreeETableExample.StringTreeETable.table),
    ADT.StringTreeETableExample.StringTreeETable.bound k t = false ->
    ADT.StringTreeETableExample.StringTreeETable.get k t = ADT.StringTreeETableExample.StringTreeETable.default.
Proof.
  intros k t H.
  unfold ADT.StringTreeETableExample.StringTreeETable.bound in H.
  unfold ADT.StringTreeETableExample.StringTreeETable.get.
  eapply SearchTree_bound_false_lookup_default.
  exact H.
Qed.

End CoqLoad_b663f0aa9e00.
