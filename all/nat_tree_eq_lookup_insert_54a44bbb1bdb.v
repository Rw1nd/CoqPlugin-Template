(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: SearchTree_lookup_insert_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54a44bbb1bdb.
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
Lemma SearchTree_lookup_insert_eq :
  forall (A : Type) (d : A) (k : nat) (v : A) (t : tree A),
    SearchTree.lookup d k (SearchTree.insert k v t) = v.
Proof.
  intros A d k v t.
  apply SearchTree.lookup_insert_eq.
Qed.

End CoqLoad_54a44bbb1bdb.
