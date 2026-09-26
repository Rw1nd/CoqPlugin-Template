(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_fold_left_plus_app_0_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_542683f480c6.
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

Lemma huff_fold_left_plus_nat_list_sum_eq :
  forall l a,
    fold_left plus l a = a + huff_nat_list_sum l.
Proof.
  induction l as [|x l IH]; intros a; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. ring.
Qed.

Lemma huff_nat_list_sum_app_eq :
  forall l1 l2,
    huff_nat_list_sum (app l1 l2) = huff_nat_list_sum l1 + huff_nat_list_sum l2.
Proof.
  induction l1 as [|x l1 IH]; intro l2; simpl.
  - reflexivity.
  - rewrite IH. ring.
Qed.


(* Extracted target lemma. *)
Lemma huff_fold_left_plus_app_0_eq :
  forall l1 l2,
    fold_left plus (app l1 l2) 0 = fold_left plus l1 0 + fold_left plus l2 0.
Proof.
  intros l1 l2.
  (* Turn both sides into sums, then apply concatenation for `huff_nat_list_sum`. *)
  repeat rewrite huff_fold_left_plus_nat_list_sum_eq.
  simpl.
  rewrite huff_nat_list_sum_app_eq.
  ring.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_542683f480c6.
