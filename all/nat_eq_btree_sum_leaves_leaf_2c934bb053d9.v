(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: sum_leaves_leaf
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2c934bb053d9.
From Coq Require Import Sorting.Permutation.

From Huffman Require Import Code BTree Build PBTree2BTree Restrict.

From Coq Require Import Lists.List Arith.Arith Bool.Bool Lia.

Import ListNotations.

Definition prefix_false {A : Type} (v : A * list bool) : A * list bool :=
  match v with
  | (a, bs) => (a, false :: bs)
  end.

Definition prefix_true {A : Type} (v : A * list bool) : A * list bool :=
  match v with
  | (a, bs) => (a, true :: bs)
  end.

Fixpoint leaf_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node l r => leaf_count l + leaf_count r
  end.


(* Extracted target lemma. *)
Lemma sum_leaves_leaf :
  forall (A : Type) (f : A -> nat) (a : A),
    Huffman.WeightTree.sum_leaves f (leaf a) = f a.
Proof.
  reflexivity.
Qed.

End CoqLoad_2c934bb053d9.
