(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETable_elements_set_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6ace737350de.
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
Theorem StringTreeETable_elements_set_empty :
  forall (k : nat) (v : ADT.StringTreeETableExample.StringTreeETable.V),
    ADT.StringTreeETableExample.StringTreeETable.elements (ADT.StringTreeETableExample.StringTreeETable.set k v ADT.StringTreeETableExample.StringTreeETable.empty) =
    (k, v) :: nil.
Proof.
  intros k v.
  unfold ADT.StringTreeETableExample.StringTreeETable.elements, ADT.StringTreeETableExample.StringTreeETable.set, ADT.StringTreeETableExample.StringTreeETable.empty.
  simpl.
  reflexivity.
Qed.

End CoqLoad_6ace737350de.
