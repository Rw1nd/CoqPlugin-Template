(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETable_get_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0021b72bd462.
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
Theorem StringTreeETable_get_empty :
  forall (k : nat),
    StringTreeETableExample.StringTreeETable.get k StringTreeETableExample.StringTreeETable.empty =
    StringTreeETableExample.StringTreeETable.default.
Proof.
  intros k.
  unfold StringTreeETableExample.StringTreeETable.get,
          StringTreeETableExample.StringTreeETable.empty.
  simpl.
  reflexivity.
Qed.

End CoqLoad_0021b72bd462.
