(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ssl_exists_tree_with_same_weight
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d7537c2a40ea.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia PeanoNat.

Import ListNotations.

Lemma ai_perm_move_to_front :
  forall {X : Type} (x : X) (l1 l2 : list X),
    Permutation (l1 ++ x :: l2) (x :: l1 ++ l2).
Proof.
  intros X x l1.
  induction l1 as [|a l1 IH]; intros l2; simpl.
  - apply Permutation_refl.
  - eapply perm_trans.
    + apply perm_skip. apply IH.
    + apply perm_swap.
Qed.

Lemma ai_permutation_map_reorder_exists :
  forall {X Y : Type} (g : X -> Y) (l1 l2 : list X),
    Permutation (map g l1) (map g l2) ->
    exists l2', Permutation l2 l2' /\ map g l2' = map g l1.
Proof.
  intros X Y g l1.
  induction l1 as [|x xs IH]; intros l2 Hperm.
  - destruct l2 as [|y l2].
    + exists []; split.
      * apply Permutation_refl.
      * reflexivity.
    + exfalso.
      pose proof (Permutation_length Hperm) as Hlen.
      simpl in Hlen.
      discriminate.
  - assert (Hin : In (g x) (map g l2)).
    { eapply Permutation_in.
      - exact Hperm.
      - simpl. left. reflexivity. }
    apply in_map_iff in Hin.
    destruct Hin as [y [Hy Hin]].
    apply in_split in Hin.
    destruct Hin as [l2a [l2b Hl2]].
    rewrite Hl2 in Hperm.
    rewrite map_app in Hperm.
    simpl in Hperm.
    rewrite Hy in Hperm.
    assert (Hfront :
      Permutation (g x :: map g xs) (g x :: map g (l2a ++ l2b))).
    {
      eapply perm_trans.
      - exact Hperm.
      - rewrite map_app.
        apply ai_perm_move_to_front.
    }
    apply Permutation_cons_inv in Hfront.
    destruct (IH (l2a ++ l2b) Hfront) as [l2' [Hperm2 Hmap2]].
    exists (y :: l2').
    split.
    + rewrite Hl2.
      eapply perm_trans.
      * apply ai_perm_move_to_front.
      * apply perm_skip. exact Hperm2.
    + simpl.
      rewrite Hmap2.
      now rewrite Hy.
Qed.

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

Lemma ssl_iff_perm_map :
  forall l1 l2 : list (btree A),
    @same_sum_leaves A f l1 l2 <->
    Permutation (map (sum_leaves f) l1) (map (sum_leaves f) l2).
Proof.
  intros l1 l2.
  split.
  - intros H.
    destruct H as [l3 [l4 [H13 [H24 Hmap]]]].
    eapply perm_trans.
    + apply Permutation_map.
      exact H13.
    + eapply perm_trans.
      * rewrite Hmap.
        apply Permutation_refl.
      * apply Permutation_sym.
        apply Permutation_map.
        exact H24.
  - intros Hperm.
    destruct (ai_permutation_map_reorder_exists (sum_leaves f) l1 l2 Hperm)
      as [l2' [Hperm2 Hmap2]].
    exists l1.
    exists l2'.
    split.
    + apply Permutation_refl.
    + split.
      * exact Hperm2.
      * symmetry. exact Hmap2.
Qed.

Lemma ssl_weight_in :
  forall (l1 l2 : list (btree A)) (n : nat),
    @same_sum_leaves A f l1 l2 ->
    In n (map (sum_leaves f) l1) <-> In n (map (sum_leaves f) l2).
Proof.
  intros l1 l2 n H.
  apply ssl_iff_perm_map in H.
  split; intro Hin.
  - eapply Permutation_in.
    + exact H.
    + exact Hin.
  - eapply Permutation_in.
    + apply Permutation_sym. exact H.
    + exact Hin.
Qed.

Definition ai_forest_weight (l : list (btree A)) : nat :=
  ai_nat_list_sum (map (sum_leaves f) l).


(* Extracted target lemma. *)
Lemma ssl_exists_tree_with_same_weight :
  forall (t : btree A) (l1 l2 : list (btree A)),
    @same_sum_leaves A f (t :: l1) l2 ->
    exists t' : btree A,
      In t' l2 /\ sum_leaves f t = sum_leaves f t'.
Proof.
  intros t l1 l2 H.
  pose proof (ssl_weight_in (t :: l1) l2 (sum_leaves f t) H) as Hiff.
  destruct Hiff as [Hlr _].
  assert (Hin : In (sum_leaves f t) (map (sum_leaves f) l2)).
  {
    apply Hlr.
    simpl.
    left.
    reflexivity.
  }
  apply in_map_iff in Hin.
  destruct Hin as [t' [Ht' Hin']].
  exists t'.
  split.
  - exact Hin'.
  - symmetry. exact Ht'.
Qed.

End SameSumLeavesFacts.
End CoqLoad_d7537c2a40ea.
