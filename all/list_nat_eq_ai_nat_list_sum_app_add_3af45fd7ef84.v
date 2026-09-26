(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_nat_list_sum_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3af45fd7ef84.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Definition ai_nat_list_sum (l : list nat) : nat :=
  fold_right Nat.add 0 l.


(* Extracted target lemma. *)
Lemma ai_nat_list_sum_app :
  forall l1 l2 : list nat,
    ai_nat_list_sum (l1 ++ l2) = ai_nat_list_sum l1 + ai_nat_list_sum l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - reflexivity.
  - rewrite IH.
    lia.
Qed.

End CoqLoad_3af45fd7ef84.
