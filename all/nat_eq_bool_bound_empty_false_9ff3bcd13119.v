(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETable_bound_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9ff3bcd13119.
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
Theorem StringTreeETable_bound_empty :
  forall (k : nat),
    ADT.StringTreeETableExample.StringTreeETable.bound k ADT.StringTreeETableExample.StringTreeETable.empty = false.
Proof.
  intros k.
  unfold ADT.StringTreeETableExample.StringTreeETable.bound, ADT.StringTreeETableExample.StringTreeETable.empty.
  simpl.
  reflexivity.
Qed.

End CoqLoad_9ff3bcd13119.
