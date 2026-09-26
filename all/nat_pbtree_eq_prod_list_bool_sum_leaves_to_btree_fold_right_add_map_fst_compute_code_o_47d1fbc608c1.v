(* Source: extracted_lemmas-gpt/Huffman/Huffman_17_theories_Huffman.v
   Target lemma: sum_leaves_compute_code_to_btree
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_47d1fbc608c1.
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

Lemma compute_code_leaf :
  forall (A : Type) (a : A),
    compute_code (leaf a) = [(a, [])].
Proof.
  reflexivity.
Qed.

Lemma compute_code_node :
  forall (A : Type) (l r : btree A),
    compute_code (node l r) =
      map prefix_false (compute_code l) ++
      map prefix_true (compute_code r).
Proof.
  reflexivity.
Qed.

Lemma map_fst_prefix_false :
  forall (A B : Type) (g : A -> B) (l : list (A * list bool)),
    map (fun x : A * list bool => g (fst x)) (map prefix_false l) =
    map (fun x : A * list bool => g (fst x)) l.
Proof.
  intros A B g l.
  induction l as [| [a bs] l IH].
  - reflexivity.
  - simpl.
    rewrite IH.
    reflexivity.
Qed.

Lemma map_fst_prefix_true :
  forall (A B : Type) (g : A -> B) (l : list (A * list bool)),
    map (fun x : A * list bool => g (fst x)) (map prefix_true l) =
    map (fun x : A * list bool => g (fst x)) l.
Proof.
  intros A B g l.
  induction l as [| [a bs] l IH].
  - reflexivity.
  - simpl.
    rewrite IH.
    reflexivity.
Qed.

Lemma fold_right_add_acc :
  forall (l : list nat) (n : nat),
    fold_right Nat.add n l = fold_right Nat.add 0 l + n.
Proof.
  intros l n.
  induction l as [|x l IH].
  - simpl.
    lia.
  - simpl.
    rewrite IH.
    lia.
Qed.

Lemma sum_leaves_compute_code :
  forall (A : Type) (f : A -> nat) (t : btree A),
    Huffman.WeightTree.sum_leaves f t =
    fold_right Nat.add 0
      (map (fun x : A * list bool => f (fst x)) (compute_code t)).
Proof.
  intros A f t.
  induction t as [a | l IHl r IHr].
  - rewrite compute_code_leaf.
    simpl.
    rewrite Nat.add_0_r.
    reflexivity.
  - rewrite compute_code_node.
    simpl.
    rewrite map_app.
    rewrite fold_right_app.
    rewrite fold_right_add_acc.
    rewrite map_fst_prefix_false.
    rewrite map_fst_prefix_true.
    rewrite <- IHl.
    rewrite <- IHr.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma sum_leaves_compute_code_to_btree :
  forall (A : Type) (f : A -> nat) (t : Huffman.PBTree.pbtree A),
    Huffman.WeightTree.sum_leaves f (to_btree t) =
    fold_right Nat.add 0
      (map (fun x : A * list bool => f (fst x))
           (compute_code (to_btree t))).
Proof.
  intros A f t.
  apply sum_leaves_compute_code.
Qed.

End CoqLoad_47d1fbc608c1.
