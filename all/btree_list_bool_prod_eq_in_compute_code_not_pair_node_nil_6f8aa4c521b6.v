(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: In_compute_code_node_nonempty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6f8aa4c521b6.
From Coq Require Import Sorting.Permutation.

From Huffman Require Import Code BTree Build PBTree2BTree Restrict.

From Coq Require Import Lists.List Arith.Arith Bool.Bool Lia.

Import ListNotations.

Definition prefix_false {A : Type} (v : A * list bool) : A * list bool :=
  match v with
  | (a, bs) => (a, false :: bs)
  end.

Definition prefix_true {A : Type} (v : A * list bool) : A * list bool :=
  match v with
  | (a, bs) => (a, true :: bs)
  end.

Fixpoint leaf_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node l r => leaf_count l + leaf_count r
  end.

Lemma compute_code_node :
  forall (A : Type) (l r : btree A),
    compute_code (node l r) =
      map prefix_false (compute_code l) ++
      map prefix_true (compute_code r).
Proof.
  reflexivity.
Qed.

Lemma In_compute_code_node_inv :
  forall (A : Type) (l r : btree A) (a : A) (bs : list bool),
    In (a, bs) (compute_code (node l r)) ->
    (exists bs', bs = false :: bs' /\ In (a, bs') (compute_code l)) \/
    (exists bs', bs = true :: bs' /\ In (a, bs') (compute_code r)).
Proof.
  intros A l r a bs H.
  rewrite compute_code_node in H.
  rewrite in_app_iff in H.
  destruct H as [H | H].
  - apply in_map_iff in H.
    destruct H as [[a' bs'] [H1 H2]].
    unfold prefix_false in H1.
    simpl in H1.
    inversion H1.
    subst.
    left.
    exists bs'.
    split.
    + reflexivity.
    + exact H2.
  - apply in_map_iff in H.
    destruct H as [[a' bs'] [H1 H2]].
    unfold prefix_true in H1.
    simpl in H1.
    inversion H1.
    subst.
    right.
    exists bs'.
    split.
    + reflexivity.
    + exact H2.
Qed.


(* Extracted target lemma. *)
Lemma In_compute_code_node_nonempty :
  forall (A : Type) (l r : btree A) (a : A) (bs : list bool),
    In (a, bs) (compute_code (node l r)) ->
    bs <> [].
Proof.
  intros A l r a bs H.
  destruct (In_compute_code_node_inv A l r a bs H) as
      [[bs' [Hbs _]] | [bs' [Hbs _]]].
  - rewrite Hbs.
    discriminate.
  - rewrite Hbs.
    discriminate.
Qed.

End CoqLoad_6f8aa4c521b6.
