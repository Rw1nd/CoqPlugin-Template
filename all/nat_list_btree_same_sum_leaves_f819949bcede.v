(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ssl_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f819949bcede.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Definition ai_nat_list_sum (l : list nat) : nat :=
  fold_right Nat.add 0 l.

Definition same_sum_leaves {A : Type} (f : A -> nat)
  (l1 l2 : list (btree A)) : Prop :=
  exists l3 : list (btree A),
  exists l4 : list (btree A),
    Permutation l1 l3 /\
    Permutation l2 l4 /\
    map (sum_leaves f) l3 = map (sum_leaves f) l4.

Section SameSumLeavesFacts.

Context {A : Type}.

Variable f : A -> nat.


(* Extracted target lemma. *)
Lemma ssl_sym :
  forall l1 l2 : list (btree A),
    @same_sum_leaves A f l1 l2 ->
    @same_sum_leaves A f l2 l1.
Proof.
  intros l1 l2 H.
  destruct H as [l3 [l4 [H13 [H24 Hmap]]]].
  exists l4.
  exists l3.
  repeat split.
  - exact H24.
  - exact H13.
  - symmetry. exact Hmap.
Qed.

End SameSumLeavesFacts.
End CoqLoad_f819949bcede.
