(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ai_forest_weight_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f5e074282b11.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Definition ai_nat_list_sum (l : list nat) : nat :=
  fold_right Nat.add 0 l.

Lemma ai_nat_list_sum_app :
  forall l1 l2 : list nat,
    ai_nat_list_sum (l1 ++ l2) = ai_nat_list_sum l1 + ai_nat_list_sum l2.
Proof.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - reflexivity.
  - rewrite IH.
    lia.
Qed.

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
Lemma ai_forest_weight_app :
  forall l1 l2 : list (btree A),
    ai_forest_weight (l1 ++ l2) = ai_forest_weight l1 + ai_forest_weight l2.
Proof.
  intros l1 l2.
  unfold ai_forest_weight.
  rewrite map_app.
  apply ai_nat_list_sum_app.
Qed.

End SameSumLeavesFacts.
End CoqLoad_f5e074282b11.
