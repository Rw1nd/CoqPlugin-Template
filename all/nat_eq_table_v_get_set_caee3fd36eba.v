(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETable_get_set_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_caee3fd36eba.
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

Lemma SearchTree_lookup_insert_neq :
  forall (A : Type) (d : A) (k1 k2 : nat) (v : A) (t : tree A),
    k1 <> k2 ->
    SearchTree.lookup d k1 (SearchTree.insert k2 v t) =
    SearchTree.lookup d k1 t.
Proof.
  intros A d k1 k2 v t Hneq.
  assert (k2 <> k1) as Hneq' by
    (intro H; apply Hneq; symmetry; exact H).
  eapply SearchTree.lookup_insert_neq; eauto.
Qed.

Definition StringListsTable_elements
  (t : ADT.StringListsTableExamples.StringListsTable.table) :
  list (nat * ADT.StringListsTableExamples.StringListsTable.V) :=
  t.

Theorem StringTreeETable_get_set_eq :
  forall (k : nat) (v : ADT.StringTreeETableExample.StringTreeETable.V) (t : ADT.StringTreeETableExample.StringTreeETable.table),
    ADT.StringTreeETableExample.StringTreeETable.get k (ADT.StringTreeETableExample.StringTreeETable.set k v t) = v.
Proof.
  intros k v t.
  unfold ADT.StringTreeETableExample.StringTreeETable.get, ADT.StringTreeETableExample.StringTreeETable.set.
  apply SearchTree_lookup_insert_eq.
Qed.

Theorem StringTreeETable_get_set_neq :
  forall (k1 k2 : nat) (v : ADT.StringTreeETableExample.StringTreeETable.V) (t : ADT.StringTreeETableExample.StringTreeETable.table),
    k1 <> k2 ->
    ADT.StringTreeETableExample.StringTreeETable.get k1 (ADT.StringTreeETableExample.StringTreeETable.set k2 v t) =
    ADT.StringTreeETableExample.StringTreeETable.get k1 t.
Proof.
  intros k1 k2 v t Hneq.
  unfold ADT.StringTreeETableExample.StringTreeETable.get, ADT.StringTreeETableExample.StringTreeETable.set.
  apply SearchTree_lookup_insert_neq.
  exact Hneq.
Qed.


(* Extracted target lemma. *)
Theorem StringTreeETable_get_set_idempotent :
  forall (k j : nat) (t : ADT.StringTreeETableExample.StringTreeETable.table),
    ADT.StringTreeETableExample.StringTreeETable.get j
      (ADT.StringTreeETableExample.StringTreeETable.set k (ADT.StringTreeETableExample.StringTreeETable.get k t) t) =
    ADT.StringTreeETableExample.StringTreeETable.get j t.
Proof.
  intros k j t.
  destruct (Nat.eq_dec j k) as [Hjk | Hjk].
  - subst j.
    rewrite StringTreeETable_get_set_eq.
    reflexivity.
  - rewrite StringTreeETable_get_set_neq.
    + reflexivity.
    + exact Hjk.
Qed.

End CoqLoad_caee3fd36eba.
