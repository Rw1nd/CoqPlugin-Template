(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: In_compute_code_node_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc9ef09e258f.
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

Lemma compute_code_node :
  forall (A : Type) (l r : btree A),
    compute_code (node l r) =
      map prefix_false (compute_code l) ++
      map prefix_true (compute_code r).
Proof.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma In_compute_code_node_right :
  forall (A : Type) (l r : btree A) (a : A) (bs : list bool),
    In (a, bs) (compute_code r) ->
    In (a, true :: bs) (compute_code (node l r)).
Proof.
  intros A l r a bs H.
  rewrite compute_code_node.
  rewrite in_app_iff.
  right.
  apply in_map_iff.
  exists (a, bs).
  split.
  - reflexivity.
  - exact H.
Qed.

End CoqLoad_fc9ef09e258f.
