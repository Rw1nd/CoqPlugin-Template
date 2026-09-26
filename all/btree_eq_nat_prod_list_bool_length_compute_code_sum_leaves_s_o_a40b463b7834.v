(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: length_compute_code_eq_sum_leaves_one
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a40b463b7834.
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

Lemma sum_leaves_const_one_leaf_count :
  forall (A : Type) (t : btree A),
    Huffman.WeightTree.sum_leaves (fun _ : A => 1) t = leaf_count t.
Proof.
  intros A t.
  induction t as [a | l IHl r IHr].
  - reflexivity.
  - simpl.
    rewrite IHl, IHr.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma length_compute_code_eq_sum_leaves_one :
  forall (A : Type) (t : btree A),
    length (compute_code t) =
    Huffman.WeightTree.sum_leaves (fun _ : A => 1) t.
Proof.
  intros A t.
  rewrite sum_leaves_const_one_leaf_count.
  apply length_compute_code.
Qed.

End CoqLoad_a40b463b7834.
