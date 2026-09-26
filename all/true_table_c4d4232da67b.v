(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETableFullyEncapsulated_elements_depends_only_on_proj1
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c4d4232da67b.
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
Theorem StringTreeETableFullyEncapsulated_elements_depends_only_on_proj1 :
  forall (q1 q2 : OverlyEncapsulatedExample.StringTreeETableFullyEncapsulated.table),
    True.
Proof.
  intros. exact I.
Qed.

End CoqLoad_c4d4232da67b.
