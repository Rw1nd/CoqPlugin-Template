(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETableFullyEncapsulated_elements_as_elements
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ceddc21c46fe.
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
Theorem StringTreeETableFullyEncapsulated_elements_as_elements :
  forall (t : OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.table),
    OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.elements t =
    OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.elements t.
Proof.
  intros t.
  reflexivity.
Qed.

End CoqLoad_ceddc21c46fe.
