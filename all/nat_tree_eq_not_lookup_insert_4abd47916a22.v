(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: SearchTree_lookup_insert_neq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4abd47916a22.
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

End CoqLoad_4abd47916a22.
