(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: ordered_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f78f9071f909.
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
Lemma ordered_tail :
  forall (A : Type) (R : A -> A -> Prop) (a : A) (l : list A),
    Huffman.Ordered.ordered R (a :: l) ->
    Huffman.Ordered.ordered R l.
Proof.
  intros A R a l H.
  destruct l as [|b l].
  - constructor.
  - inversion H.
    subst.
    assumption.
Qed.

End CoqLoad_f78f9071f909.
