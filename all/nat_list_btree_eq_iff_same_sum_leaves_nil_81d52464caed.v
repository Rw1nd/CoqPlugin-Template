(* Source: extracted_lemmas-gpt/Huffman/Huffman_18_theories_SameSumLeaves.v
   Target lemma: ssl_nil_iff_r
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_81d52464caed.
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

Lemma ssl_length :
  forall l1 l2 : list (btree A),
    @same_sum_leaves A f l1 l2 ->
    length l1 = length l2.
Proof.
  intros l1 l2 H.
  apply ssl_iff_perm_map in H.
  pose proof (Permutation_length H) as Hlen.
  repeat rewrite map_length in Hlen.
  exact Hlen.
Qed.

Lemma ssl_nil :
  @same_sum_leaves A f [] [].
Proof.
  apply ssl_refl.
Qed.

Lemma ssl_nil_inv_l :
  forall l : list (btree A),
    @same_sum_leaves A f [] l ->
    l = [].
Proof.
  intros l H.
  pose proof (ssl_length [] l H) as Hlen.
  destruct l as [|t l'].
  - reflexivity.
  - simpl in Hlen.
    discriminate.
Qed.

Lemma ssl_nil_inv_r :
  forall l : list (btree A),
    @same_sum_leaves A f l [] ->
    l = [].
Proof.
  intros l H.
  apply ssl_nil_inv_l.
  apply ssl_sym.
  exact H.
Qed.


(* Extracted target lemma. *)
Lemma ssl_nil_iff_r :
  forall l : list (btree A),
    @same_sum_leaves A f l [] <-> l = [].
Proof.
  intros l.
  split.
  - apply ssl_nil_inv_r.
  - intro Hl.
    subst l.
    apply ssl_nil.
Qed.

End SameSumLeavesFacts.
End CoqLoad_81d52464caed.
