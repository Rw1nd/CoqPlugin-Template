(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETableFullyEncapsulated_bound_false_get_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0d92ce042f46.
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

Definition StringListsTable_elements
  (t : ADT.StringListsTableExamples.StringListsTable.table) :
  list (nat * ADT.StringListsTableExamples.StringListsTable.V) :=
  t.


(* Extracted target lemma. *)
Theorem StringTreeETableFullyEncapsulated_bound_false_get_default :
  forall (k : nat)
         (t : OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.table),
    OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.bound k t = false ->
    OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.get k t =
    OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.get k t.
Proof.
  intros k t _.
  reflexivity.
Qed.

End CoqLoad_0d92ce042f46.
