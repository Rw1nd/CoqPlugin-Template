(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: sum_leaves_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ef9107dfe0c1.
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
Lemma sum_leaves_ext :
  forall (A : Type) (f g : A -> nat) (t : btree A),
    (forall x : A, f x = g x) ->
    Huffman.WeightTree.sum_leaves f t = Huffman.WeightTree.sum_leaves g t.
Proof.
  intros A f g t Hfg.
  induction t as [a | l IHl r IHr].
  - simpl.
    apply Hfg.
  - simpl.
    rewrite IHl, IHr.
    reflexivity.
Qed.

End CoqLoad_ef9107dfe0c1.
