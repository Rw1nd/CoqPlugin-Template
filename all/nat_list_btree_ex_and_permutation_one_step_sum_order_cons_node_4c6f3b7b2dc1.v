(* Source: extracted_lemmas-gpt/Huffman/Huffman_22_theories_OneStep.v
   Target lemma: one_step_first_le_second
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4c6f3b7b2dc1.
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

Lemma sum_order_trans :
  forall (A : Type) (f : A -> nat) (x y z : btree A),
    sum_order f x y ->
    sum_order f y z ->
    sum_order f x z.
Proof.
  intros A f x y z Hxy Hyz.
  unfold sum_order in *.
  lia.
Qed.

Lemma ordered_cons_inv_lemma :
  forall (A : Type) (ord : A -> A -> Prop) (a b : A) (l : list A),
    ordered ord (a :: b :: l) ->
    ord a b /\ ordered ord (b :: l).
Proof.
  intros A ord a b l Hord.
  inversion Hord; subst.
  auto.
Qed.

Lemma ordered_sum_order_head_le_all :
  forall (A : Type) (f : A -> nat) (a : btree A) (l : list (btree A)) (x : btree A),
    ordered (sum_order f) (a :: l) ->
    In x l ->
    sum_order f a x.
Proof.
  intros A f a l x Hord Hin.
  revert a Hord Hin.
  induction l as [|b l IH]; intros a Hord Hin.
  - contradiction.
  - inversion Hord as [| | ? ? ? Hab Htail]; subst.
    simpl in Hin.
    destruct Hin as [Hx | Hin].
    + subst; exact Hab.
    + eapply sum_order_trans.
      * exact Hab.
      * apply IH; [ exact Htail | exact Hin ].
Qed.

Lemma ordered_sum_order_second_le_all :
  forall (A : Type) (f : A -> nat)
         (a b : btree A) (l : list (btree A)) (x : btree A),
    ordered (sum_order f) (a :: b :: l) ->
    In x l ->
    sum_order f b x.
Proof.
  intros A f a b l x Hord Hin.
  destruct (ordered_cons_inv_lemma (btree A) (sum_order f) a b l Hord) as [_ Htail].
  eapply ordered_sum_order_head_le_all.
  - exact Htail.
  - exact Hin.
Qed.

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

Theorem one_step_first_two_are_minima :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    exists l3 t1 t2,
      ordered (sum_order f) (t1 :: t2 :: l3) /\
      Permutation l1 (t1 :: t2 :: l3) /\
      Permutation l2 (node t1 t2 :: l3) /\
      (forall x, In x (t2 :: l3) -> sum_order f t1 x) /\
      (forall x, In x l3 -> sum_order f t2 x).
Proof.
  intros A f l1 l2 Hstep.
  destruct (one_step_inv A f l1 l2 Hstep) as [l3 [t1 [t2 [Hord [Hperm1 Hperm2]]]]].
  exists l3, t1, t2.
  repeat split; try assumption.
  - intros x Hin.
    eapply ordered_sum_order_head_le_all.
    + exact Hord.
    + exact Hin.
  - intros x Hin.
    eapply ordered_sum_order_second_le_all.
    + exact Hord.
    + exact Hin.
Qed.


(* Extracted target lemma. *)
Theorem one_step_first_le_second :
  forall (A : Type) (f : A -> nat)
         (l1 l2 : list (btree A)),
    one_step f l1 l2 ->
    exists l3 t1 t2,
      Permutation l1 (t1 :: t2 :: l3) /\
      Permutation l2 (node t1 t2 :: l3) /\
      sum_order f t1 t2.
Proof.
  intros A f l1 l2 Hstep.
  destruct (one_step_first_two_are_minima A f l1 l2 Hstep)
    as [l3 [t1 [t2 [_ [Hperm1 [Hperm2 [Hmin1 _]]]]]]].
  exists l3, t1, t2.
  repeat split; try assumption.
  apply Hmin1.
  simpl.
  left.
  reflexivity.
Qed.

End CoqLoad_4c6f3b7b2dc1.
