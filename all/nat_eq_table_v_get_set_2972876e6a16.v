(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringFunTable_get_set_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2972876e6a16.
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

Theorem StringFunTable_get_set_eq :
  forall (k : nat) (v : ADT.FunTableExamples.StringFunTable.V)
         (t : ADT.FunTableExamples.StringFunTable.table),
    ADT.FunTableExamples.StringFunTable.get k
      (ADT.FunTableExamples.StringFunTable.set k v t) = v.
Proof.
  intros k v t.
  apply ADT.FunTableExamples.StringFunTable.get_set_same.
Qed.

Theorem StringFunTable_get_set_neq :
  forall (k1 k2 : nat) (v : ADT.FunTableExamples.StringFunTable.V)
         (t : ADT.FunTableExamples.StringFunTable.table),
    k1 <> k2 ->
    ADT.FunTableExamples.StringFunTable.get k1
      (ADT.FunTableExamples.StringFunTable.set k2 v t) =
    ADT.FunTableExamples.StringFunTable.get k1 t.
Proof.
  intros k1 k2 v t Hneq.
  apply (ADT.FunTableExamples.StringFunTable.get_set_other k2 k1 v t).
  intro Heq.
  apply Hneq.
  symmetry.
  exact Heq.
Qed.


(* Extracted target lemma. *)
Theorem StringFunTable_get_set_idempotent :
  forall (k j : nat)
         (t : ADT.FunTableExamples.StringFunTable.table),
    ADT.FunTableExamples.StringFunTable.get j
      (ADT.FunTableExamples.StringFunTable.set k
         (ADT.FunTableExamples.StringFunTable.get k t) t) =
    ADT.FunTableExamples.StringFunTable.get j t.
Proof.
  intros k j t.
  destruct (Nat.eq_dec j k) as [Hjk | Hjk].
  - subst j.
    rewrite StringFunTable_get_set_eq.
    reflexivity.
  - rewrite StringFunTable_get_set_neq.
    + reflexivity.
    + exact Hjk.
Qed.

End CoqLoad_2972876e6a16.
