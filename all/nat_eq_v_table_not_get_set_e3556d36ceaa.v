(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringFunTable_get_set_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e3556d36ceaa.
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


(* Extracted target lemma. *)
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

End CoqLoad_e3556d36ceaa.
