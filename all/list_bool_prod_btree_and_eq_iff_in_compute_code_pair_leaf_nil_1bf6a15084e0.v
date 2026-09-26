(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: In_compute_code_leaf_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1bf6a15084e0.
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


(* Extracted target lemma. *)
Lemma In_compute_code_leaf_iff :
  forall (A : Type) (x a : A) (bs : list bool),
    In (a, bs) (compute_code (leaf x)) <-> a = x /\ bs = [].
Proof.
  intros A x a bs.
  rewrite compute_code_leaf.
  simpl.
  split.
  - intros [H | H].
    + inversion H.
      subst.
      split; reflexivity.
    + contradiction.
  - intros [H1 H2].
    subst.
    simpl.
    auto.
Qed.

End CoqLoad_1bf6a15084e0.
