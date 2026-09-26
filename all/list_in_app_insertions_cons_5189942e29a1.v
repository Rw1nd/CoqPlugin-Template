(* Source: extracted_lemmas-gpt/Huffman/Huffman_16_theories_Cover.v
   Target lemma: insertions_complete_split
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5189942e29a1.
From Huffman Require Export BTree.

From Coq Require Import Sorting.Permutation ArithRing.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Set Implicit Arguments.

Section EnumeratePermutations.

Variable X : Type.

Fixpoint insertions (x : X) (l : list X) : list (list X) :=
  match l with
  | [] => [[x]]
  | y :: ys => (x :: y :: ys) :: map (cons y) (insertions x ys)
  end.

Fixpoint all_permutations (l : list X) : list (list X) :=
  match l with
  | [] => [[]]
  | x :: xs => flat_map (insertions x) (all_permutations xs)
  end.


(* Extracted target lemma. *)
Lemma insertions_complete_split :
  forall (x : X) l1 l2, In (l1 ++ x :: l2) (insertions x (l1 ++ l2)).
Proof.
  intros x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - destruct l2 as [|b l2]; simpl.
    + left. reflexivity.
    + left. reflexivity.
  - right. apply in_map. exact (IH l2).
Qed.

End EnumeratePermutations.
End CoqLoad_5189942e29a1.
