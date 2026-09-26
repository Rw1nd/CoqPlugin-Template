(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringFunTable_get_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2d7365c49066.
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
Theorem StringFunTable_get_empty :
  forall (k : nat),
    ADT.FunTableExamples.StringFunTable.get k ADT.FunTableExamples.StringFunTable.empty =
    ADT.FunTableExamples.StringFunTable.default.
Proof.
  intros k.
  apply ADT.FunTableExamples.StringFunTable.get_empty_default.
Qed.

End CoqLoad_2d7365c49066.
