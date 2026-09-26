(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringFunTable_get_set_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bba8f292bd9e.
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
Theorem StringFunTable_get_set_eq :
  forall (k : nat) (v : ADT.FunTableExamples.StringFunTable.V)
         (t : ADT.FunTableExamples.StringFunTable.table),
    ADT.FunTableExamples.StringFunTable.get k
      (ADT.FunTableExamples.StringFunTable.set k v t) = v.
Proof.
  intros k v t.
  apply ADT.FunTableExamples.StringFunTable.get_set_same.
Qed.

End CoqLoad_bba8f292bd9e.
