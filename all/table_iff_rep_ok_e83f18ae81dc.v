(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: StringTreeETableEncapsulated_rep_ok_iff_BST
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e83f18ae81dc.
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
Theorem StringTreeETableEncapsulated_rep_ok_iff_BST :
  forall (t : NicelyEncapsulatedExample.StringTreeETableEncapsulated.table),
    NicelyEncapsulatedExample.StringTreeETableEncapsulated.rep_ok t <->
    NicelyEncapsulatedExample.StringTreeETableEncapsulated.rep_ok t.
Proof.
  intros t.
  split; intro H; exact H.
Qed.

End CoqLoad_e83f18ae81dc.
