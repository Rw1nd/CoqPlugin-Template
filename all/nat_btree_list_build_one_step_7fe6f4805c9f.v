(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: build_step_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7fe6f4805c9f.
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
Lemma build_step_intro :
  forall (A : Type) (f : A -> nat) (t : btree A)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    build f l2 t ->
    build f l1 t.
Proof.
  intros A f t l1 l2 H12 H2.
  eapply build_step.
  - exact H12.
  - exact H2.
Qed.

End CoqLoad_7fe6f4805c9f.
