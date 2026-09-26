(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETableEncapsulated_bound_as_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc1184f1e40c.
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
Theorem StringTreeETableEncapsulated_bound_as_bound :
  forall (k : nat)
         (t : NicelyEncapsulatedExample.StringTreeETableEncapsulated.table),
    NicelyEncapsulatedExample.StringTreeETableEncapsulated.bound k t =
    NicelyEncapsulatedExample.StringTreeETableEncapsulated.bound k t.
Proof.
  intros k t.
  reflexivity.
Qed.

End CoqLoad_fc1184f1e40c.
