(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: sl_node_assoc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_07e1e75bc742.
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
Lemma sl_node_assoc :
  forall t1 t2 t3 : btree A,
    sum_leaves f (node t1 (node t2 t3)) =
    sum_leaves f (node (node t1 t2) t3).
Proof.
  intros t1 t2 t3.
  simpl.
  apply Nat.add_assoc.
Qed.

End SameSumLeavesFacts.
End CoqLoad_07e1e75bc742.
