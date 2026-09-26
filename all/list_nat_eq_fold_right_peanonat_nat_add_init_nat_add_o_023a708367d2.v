(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: fold_right_add_acc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_023a708367d2.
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
Lemma fold_right_add_acc :
  forall (l : list nat) (n : nat),
    fold_right Nat.add n l = fold_right Nat.add 0 l + n.
Proof.
  intros l n.
  induction l as [|x l IH].
  - simpl.
    lia.
  - simpl.
    rewrite IH.
    lia.
Qed.

End CoqLoad_023a708367d2.
