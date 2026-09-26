(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: SearchTree_lookup_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce053c42a85c.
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
Lemma SearchTree_lookup_empty :
  forall (A : Type) (d : A) (k : nat),
    SearchTree.lookup d k (@SearchTree.empty_tree A) = d.
Proof.
  intros A d k.
  unfold SearchTree.empty_tree.
  simpl.
  reflexivity.
Qed.

End CoqLoad_ce053c42a85c.
