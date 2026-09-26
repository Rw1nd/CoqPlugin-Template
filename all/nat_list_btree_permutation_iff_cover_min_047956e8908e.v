(* Source: extracted_lemmas-gpt/Huffman/Huffman_9_theories_CoverMin.v
   Target lemma: huff_cover_min_perm_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_047956e8908e.
From Coq Require Import Sorting.Permutation.

From Huffman Require Export Cover WeightTree.

From Coq Require Import Lists.List Lia.

Import ListNotations.

Definition cover_min {A : Type} (f : A -> nat) (l : list (btree A)) (t1 : btree A) : Prop :=
  cover l t1 /\
  (forall t2 : btree A, cover l t2 -> weight_tree f t1 <= weight_tree f t2).

Arguments cover_min {A} f l t1.

Lemma huff_perm_singleton_eq :
  forall (A : Type) (x : A) (l : list A),
    Permutation [x] l -> l = [x].
Proof.
  intros A x l Hperm.
  pose proof (Permutation_length Hperm) as Hlen.
  destruct l as [|y l'].
  - simpl in Hlen. discriminate.
  - destruct l' as [|z l''].
    + assert (Hin : In x [y]).
      {
        eapply Permutation_in.
        - exact Hperm.
        - simpl. auto.
      }
      simpl in Hin. destruct Hin as [Hxy | []]. subst. reflexivity.
    + simpl in Hlen. discriminate.
Qed.

Lemma huff_cover_perm_invariant :
  forall (A : Type) (l1 l2 : list (btree A)) (t : btree A),
    Permutation l1 l2 ->
    cover l1 t ->
    cover l2 t.
Proof.
  intros A l1 l2 t HP HC.
  revert l2 HP.
  induction HC as [t|l1 l2 t1 t2 t3 HP12 HC IH]; intros l HP.
  - apply huff_perm_singleton_eq in HP.
    subst l. constructor.
  - eapply cover_node.
    + eapply Permutation_trans.
      * apply Permutation_sym. exact HP.
      * exact HP12.
    + exact HC.
Qed.

Fixpoint huff_leaf_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node t1 t2 => huff_leaf_count t1 + huff_leaf_count t2
  end.

Fixpoint huff_forest_leaf_count {A : Type} (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => huff_leaf_count t + huff_forest_leaf_count l'
  end.

Fixpoint huff_forest_sum_leaves {A : Type} (f : A -> nat) (l : list (btree A)) : nat :=
  match l with
  | [] => 0
  | t :: l' => sum_leaves f t + huff_forest_sum_leaves f l'
  end.

Lemma huff_cover_min_perm_invariant :
  forall (A : Type) (f : A -> nat) (l1 l2 : list (btree A)) (t : btree A),
    Permutation l1 l2 ->
    cover_min f l1 t ->
    cover_min f l2 t.
Proof.
  intros A f l1 l2 t HP Hmin.
  destruct Hmin as [Hc Hleast].
  split.
  - eapply huff_cover_perm_invariant; eauto.
  - intros u Hu.
    apply Hleast.
    eapply huff_cover_perm_invariant.
    + apply Permutation_sym. exact HP.
    + exact Hu.
Qed.


(* Extracted target lemma. *)
Lemma huff_cover_min_perm_iff :
  forall (A : Type) (f : A -> nat) (l1 l2 : list (btree A)) (t : btree A),
    Permutation l1 l2 ->
    (cover_min f l1 t <-> cover_min f l2 t).
Proof.
  intros A f l1 l2 t HP.
  split; intro Hmin.
  - eapply huff_cover_min_perm_invariant; eauto.
  - eapply huff_cover_min_perm_invariant.
    + apply Permutation_sym. exact HP.
    + exact Hmin.
Qed.

End CoqLoad_047956e8908e.
