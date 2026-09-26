(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: compute_code_to_btree_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e6b21d0d6805.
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

Lemma compute_code_leaf :
  forall (A : Type) (a : A),
    compute_code (leaf a) = [(a, [])].
Proof.
  reflexivity.
Qed.

Lemma compute_code_node :
  forall (A : Type) (l r : btree A),
    compute_code (node l r) =
      map prefix_false (compute_code l) ++
      map prefix_true (compute_code r).
Proof.
  reflexivity.
Qed.

Lemma leaf_count_positive :
  forall (A : Type) (t : btree A),
    0 < leaf_count t.
Proof.
  intros A t.
  induction t; simpl; lia.
Qed.

Lemma length_compute_code :
  forall (A : Type) (t : btree A),
    length (compute_code t) = leaf_count t.
Proof.
  intros A t.
  induction t as [a | l IHl r IHr].
  - rewrite compute_code_leaf.
    simpl.
    reflexivity.
  - rewrite compute_code_node.
    simpl.
    rewrite app_length.
    rewrite map_length.
    rewrite map_length.
    rewrite IHl.
    rewrite IHr.
    lia.
Qed.

Lemma length_compute_code_positive :
  forall (A : Type) (t : btree A),
    0 < length (compute_code t).
Proof.
  intros A t.
  rewrite length_compute_code.
  apply leaf_count_positive.
Qed.

Lemma compute_code_nonempty :
  forall (A : Type) (t : btree A),
    compute_code t <> [].
Proof.
  intros A t H.
  pose proof (length_compute_code_positive A t) as Hlen.
  rewrite H in Hlen.
  simpl in Hlen.
  lia.
Qed.


(* Extracted target lemma. *)
Lemma compute_code_to_btree_nonempty :
  forall (A : Type) (t : Huffman.PBTree.pbtree A),
    compute_code (to_btree t) <> [].
Proof.
  intros A t.
  apply compute_code_nonempty.
Qed.

End CoqLoad_e6b21d0d6805.
