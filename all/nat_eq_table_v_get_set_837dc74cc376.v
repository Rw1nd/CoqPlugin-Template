(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringListsTable_get_set_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_837dc74cc376.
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

Theorem StringListsTable_get_set_eq :
  forall (k : nat)
         (v : ADT.StringListsTableExamples.StringListsTable.V)
         (t : ADT.StringListsTableExamples.StringListsTable.table),
    ADT.StringListsTableExamples.StringListsTable.get k
      (ADT.StringListsTableExamples.StringListsTable.set k v t) = v.
Admitted.

Theorem StringListsTable_get_set_neq :
  forall (k1 k2 : nat)
         (v : ADT.StringListsTableExamples.StringListsTable.V)
         (t : ADT.StringListsTableExamples.StringListsTable.table),
    k1 <> k2 ->
    ADT.StringListsTableExamples.StringListsTable.get k1
      (ADT.StringListsTableExamples.StringListsTable.set k2 v t) =
    ADT.StringListsTableExamples.StringListsTable.get k1 t.
Admitted.


(* Extracted target lemma. *)
Theorem StringListsTable_get_set_idempotent :
  forall (k j : nat)
         (t : ADT.StringListsTableExamples.StringListsTable.table),
    ADT.StringListsTableExamples.StringListsTable.get j
      (ADT.StringListsTableExamples.StringListsTable.set k
         (ADT.StringListsTableExamples.StringListsTable.get k t) t) =
    ADT.StringListsTableExamples.StringListsTable.get j t.
Proof.
  intros k j t.
  destruct (Nat.eq_dec j k) as [Hjk | Hjk].
  - subst j.
    rewrite StringListsTable_get_set_eq.
    reflexivity.
  - rewrite
      (StringListsTable_get_set_neq j k
         (ADT.StringListsTableExamples.StringListsTable.get k t) t Hjk).
    reflexivity.
Qed.

End CoqLoad_837dc74cc376.
