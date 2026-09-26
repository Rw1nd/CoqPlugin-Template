(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: sl_node_compat
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_399619339acc.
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
Lemma sl_node_compat :
  forall t1 t1' t2 t2' : btree A,
    sum_leaves f t1 = sum_leaves f t1' ->
    sum_leaves f t2 = sum_leaves f t2' ->
    sum_leaves f (node t1 t2) = sum_leaves f (node t1' t2').
Proof.
  intros t1 t1' t2 t2' H1 H2.
  simpl.
  now rewrite H1, H2.
Qed.

End SameSumLeavesFacts.
End CoqLoad_399619339acc.
