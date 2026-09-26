(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: sum_leaves_node
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a95626cc9ce0.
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
Lemma sum_leaves_node :
  forall (A : Type) (f : A -> nat) (l r : btree A),
    Huffman.WeightTree.sum_leaves f (node l r) =
    Huffman.WeightTree.sum_leaves f l + Huffman.WeightTree.sum_leaves f r.
Proof.
  reflexivity.
Qed.

End CoqLoad_a95626cc9ce0.
