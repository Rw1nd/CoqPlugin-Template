(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: ordered_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_14a379969dba.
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
Lemma ordered_cons_inv :
  forall (A : Type) (R : A -> A -> Prop) (a b : A) (l : list A),
    Huffman.Ordered.ordered R (a :: b :: l) ->
    R a b /\ Huffman.Ordered.ordered R (b :: l).
Proof.
  intros A R a b l H.
  inversion H.
  subst.
  auto.
Qed.

End CoqLoad_14a379969dba.
