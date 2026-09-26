(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_forest_weight_merge
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad80635d3597.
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

Definition ai_forest_weight (l : list (btree A)) : nat :=
  ai_nat_list_sum (map (sum_leaves f) l).


(* Extracted target lemma. *)
Lemma ai_forest_weight_merge :
  forall (t1 t2 : btree A) (l : list (btree A)),
    ai_forest_weight (node t1 t2 :: l) =
    ai_forest_weight (t1 :: t2 :: l).
Proof.
  intros t1 t2 l.
  unfold ai_forest_weight, ai_nat_list_sum.
  simpl.
  rewrite <- Nat.add_assoc.
  reflexivity.
Qed.

End SameSumLeavesFacts.
End CoqLoad_ad80635d3597.
