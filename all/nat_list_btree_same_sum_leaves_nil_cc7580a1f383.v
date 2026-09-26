(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ssl_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cc7580a1f383.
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

Lemma ssl_refl :
  forall l : list (btree A),
    @same_sum_leaves A f l l.
Proof.
  intros l.
  exists l.
  exists l.
  split.
  - apply Permutation_refl.
  - split.
    + apply Permutation_refl.
    + reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma ssl_nil :
  @same_sum_leaves A f [] [].
Proof.
  apply ssl_refl.
Qed.

End SameSumLeavesFacts.
End CoqLoad_cc7580a1f383.
