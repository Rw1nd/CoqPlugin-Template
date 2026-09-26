(* Source: extracted_lemmas-gpt/Huffman/Huffman_22_theories_OneStep.v
   Target lemma: one_step_length_pred
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a6624962a039.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export WeightTree Ordered SameSumLeaves.

From Coq Require Import List Lia Arith.Wf_nat.

Import ListNotations.

Definition one_step {A : Type} (f : A -> nat) (l1 l2 : list (btree A)) : Prop :=
  exists l3 : list (btree A),
    exists t1 : btree A,
      exists t2 : btree A,
        ordered (sum_order f) (t1 :: t2 :: l3) /\
        Permutation l1 (t1 :: t2 :: l3) /\
        Permutation l2 (node t1 t2 :: l3).

Fixpoint forest_sum {A : Type} (f : A -> nat) (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => sum_leaves f t + forest_sum f l'
  end.

Fixpoint leaves_of_tree {A : Type} (t : btree A) : list A :=
  match t with
  | leaf a => [a]
  | node t1 t2 => leaves_of_tree t1 ++ leaves_of_tree t2
  end.

Fixpoint forest_leaves {A : Type} (l : list (btree A)) : list A :=
  match l with
  | [] => []
  | t :: l' => leaves_of_tree t ++ forest_leaves l'
  end.

Lemma one_step_inv :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    exists l3 : list (btree A),
      exists t1 : btree A,
        exists t2 : btree A,
          ordered (sum_order f) (t1 :: t2 :: l3) /\
          Permutation l1 (t1 :: t2 :: l3) /\
          Permutation l2 (node t1 t2 :: l3).
Proof.
  intros A f l1 l2 H.
  unfold one_step in H.
  exact H.
Qed.

Lemma one_step_length :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    length l1 = S (length l2).
Proof.
  intros A f l1 l2 Hstep.
  destruct (one_step_inv A f l1 l2 Hstep) as [l3 [t1 [t2 [_ [Hperm1 Hperm2]]]]].
  pose proof (Permutation_length Hperm1) as Hlen1.
  pose proof (Permutation_length Hperm2) as Hlen2.
  simpl in Hlen1, Hlen2.
  lia.
Qed.


(* Extracted target lemma. *)
Lemma one_step_length_pred :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    length l2 = Nat.pred (length l1).
Proof.
  intros A f l1 l2 Hstep.
  pose proof (one_step_length A f l1 l2 Hstep) as Hlen.
  destruct l1 as [|x l1'].
  - exfalso.
    pose proof (one_step_length A f [] l2 Hstep) as H.
    simpl in H.
    lia.
  - simpl.
    simpl in Hlen.
    (* From one_step_length: S (length l1') = S (length l2). *)
    inversion Hlen; subst; reflexivity.
Qed.

End CoqLoad_a6624962a039.
