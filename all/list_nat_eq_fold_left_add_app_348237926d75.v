(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_fold_left_plus_app_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_348237926d75.
From Coq Require Import ArithRing Sorting.Permutation.

From Huffman Require Export WeightTree Ordered.

From Coq Require Import Lists.List.

Section HuffmanProd2ListLemmas.

Variable A : Type.

Variable f : A -> nat.

Fixpoint huff_nat_list_sum (l : list nat) : nat :=
  match l with
  | nil => 0
  | x :: l' => x + huff_nat_list_sum l'
  end.


(* Extracted target lemma. *)
Lemma huff_fold_left_plus_app_eq :
  forall l1 l2 a,
    fold_left plus (app l1 l2) a = fold_left plus l2 (fold_left plus l1 a).
Proof.
  induction l1 as [|x l1 IH]; intros l2 a; simpl.
  - reflexivity.
  - apply IH.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_348237926d75.
