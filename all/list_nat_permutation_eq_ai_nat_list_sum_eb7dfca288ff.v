(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_nat_list_sum_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb7dfca288ff.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Definition ai_nat_list_sum (l : list nat) : nat :=
  fold_right Nat.add 0 l.


(* Extracted target lemma. *)
Lemma ai_nat_list_sum_perm :
  forall l1 l2 : list nat,
    Permutation l1 l2 ->
    ai_nat_list_sum l1 = ai_nat_list_sum l2.
Proof.
  intros l1 l2 Hperm.
  induction Hperm; simpl.
  - reflexivity.
  - now rewrite IHHperm.
  - lia.
  - now rewrite IHHperm1, IHHperm2.
Qed.

End CoqLoad_eb7dfca288ff.
