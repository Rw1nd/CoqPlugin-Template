(* Source: extracted_lemmas-gpt/VFA/VFA_5_ADT.v
   Target lemma: SearchTree_bound_insert_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d8c5804210f4.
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
Lemma SearchTree_bound_insert_eq :
  forall (A : Type) (k : nat) (v : A) (t : tree A),
    SearchTree.bound k (SearchTree.insert k v t) = true.
Proof.
  intros A k v t.
  induction t as [| l IHl k' v' r IHr].
  - simpl.
    unfold SearchTree.bound, SearchTree.insert.
    rewrite Nat.ltb_irrefl.
    destruct (k >? k) eqn:Hgt; cbn.
    + exfalso.
      unfold gtb in Hgt.
      rewrite Nat.ltb_irrefl in Hgt.
      discriminate.
    + reflexivity.
  - simpl.
    destruct (k <? k') eqn:Hlt.
    + simpl.
      rewrite Hlt.
      exact IHl.
    + simpl.
      destruct (k >? k') eqn:Hgt.
      * simpl.
        rewrite Hlt.
        rewrite Hgt.
        exact IHr.
      * simpl.
        unfold SearchTree.bound, SearchTree.insert.
        simpl.
        rewrite Nat.ltb_irrefl.
        unfold gtb.
        rewrite Nat.ltb_irrefl.
        reflexivity.
Qed.

End CoqLoad_d8c5804210f4.
