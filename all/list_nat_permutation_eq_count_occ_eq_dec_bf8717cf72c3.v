(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_count_occ_perm_nat
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf8717cf72c3.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Definition ai_nat_list_sum (l : list nat) : nat :=
  fold_right Nat.add 0 l.


(* Extracted target lemma. *)
Lemma ai_count_occ_perm_nat :
  forall l1 l2 : list nat,
    Permutation l1 l2 ->
    forall n : nat,
      count_occ Nat.eq_dec l1 n = count_occ Nat.eq_dec l2 n.
Proof.
  intros l1 l2 Hperm.
  induction Hperm; intros n; simpl.
  - reflexivity.
  - destruct (Nat.eq_dec x n); simpl; rewrite IHHperm; reflexivity.
  - destruct (Nat.eq_dec y n); destruct (Nat.eq_dec x n); simpl; lia.
  - rewrite IHHperm1, IHHperm2. reflexivity.
Qed.

End CoqLoad_bf8717cf72c3.
