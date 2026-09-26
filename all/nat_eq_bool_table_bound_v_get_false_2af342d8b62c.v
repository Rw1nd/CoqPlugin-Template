(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETableEncapsulated_bound_false_get_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2af342d8b62c.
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
Theorem StringTreeETableEncapsulated_bound_false_get_default :
  forall (k : nat)
         (t : NicelyEncapsulatedExample.StringTreeETableEncapsulated.table),
    NicelyEncapsulatedExample.StringTreeETableEncapsulated.bound k t = false ->
    NicelyEncapsulatedExample.StringTreeETableEncapsulated.get k t =
    NicelyEncapsulatedExample.StringTreeETableEncapsulated.get k t.
Proof.
  intros k t _.
  reflexivity.
Qed.

End CoqLoad_2af342d8b62c.
