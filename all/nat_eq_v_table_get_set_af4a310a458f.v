(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETable_get_set_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_af4a310a458f.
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

Lemma SearchTree_lookup_insert_eq :
  forall (A : Type) (d : A) (k : nat) (v : A) (t : tree A),
    SearchTree.lookup d k (SearchTree.insert k v t) = v.
Proof.
  intros A d k v t.
  apply SearchTree.lookup_insert_eq.
Qed.

Definition StringListsTable_elements
  (t : ADT.StringListsTableExamples.StringListsTable.table) :
  list (nat * ADT.StringListsTableExamples.StringListsTable.V) :=
  t.


(* Extracted target lemma. *)
Theorem StringTreeETable_get_set_eq :
  forall (k : nat) (v : ADT.StringTreeETableExample.StringTreeETable.V) (t : ADT.StringTreeETableExample.StringTreeETable.table),
    ADT.StringTreeETableExample.StringTreeETable.get k (ADT.StringTreeETableExample.StringTreeETable.set k v t) = v.
Proof.
  intros k v t.
  unfold ADT.StringTreeETableExample.StringTreeETable.get, ADT.StringTreeETableExample.StringTreeETable.set.
  apply SearchTree_lookup_insert_eq.
Qed.

End CoqLoad_af4a310a458f.
