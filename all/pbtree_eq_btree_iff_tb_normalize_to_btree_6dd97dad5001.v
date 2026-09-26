(* Source: extracted_lemmas-gpt/Huffman/Huffman_7_theories_PBTree2BTree.v
   Target lemma: tb_normalize_iff_to_btree_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6dd97dad5001.
From Coq Require Export Compare_dec.

From Huffman Require Export AuxLib Code Build ISort.

From Huffman Require Export UniqueKey PBTree BTree.

From Coq Require Import List Arith Lia.

Import ListNotations.

Fixpoint to_btree {A : Type} (a : pbtree A) : btree A :=
  match a with
  | pbleaf b => leaf b
  | pbleft l1 => to_btree l1
  | pbright l1 => to_btree l1
  | pbnode l1 l2 => node (to_btree l1) (to_btree l2)
  end.

Fixpoint tb_of_btree {A : Type} (t : btree A) : pbtree A :=
  match t with
  | leaf x => pbleaf x
  | node l r => pbnode (tb_of_btree l) (tb_of_btree r)
  end.

Fixpoint tb_normalize {A : Type} (t : pbtree A) : pbtree A :=
  match t with
  | pbleaf x => pbleaf x
  | pbleft t1 => tb_normalize t1
  | pbright t1 => tb_normalize t1
  | pbnode l r => pbnode (tb_normalize l) (tb_normalize r)
  end.

Inductive tb_normalized {A : Type} : pbtree A -> Prop :=
| tb_normalized_leaf : forall x, tb_normalized (pbleaf x)
| tb_normalized_node :
    forall l r,
      tb_normalized l ->
      tb_normalized r ->
      tb_normalized (pbnode l r).

Definition tb_equiv {A : Type} (s t : pbtree A) : Prop :=
  to_btree s = to_btree t.

Fixpoint tb_wraps {A : Type} (bs : list bool) (t : pbtree A) : pbtree A :=
  match bs with
  | [] => t
  | b :: bs' =>
      if b then pbright (tb_wraps bs' t) else pbleft (tb_wraps bs' t)
  end.

Fixpoint tb_bt_leaf_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node l r => tb_bt_leaf_count l + tb_bt_leaf_count r
  end.

Fixpoint tb_pb_leaf_count {A : Type} (t : pbtree A) : nat :=
  match t with
  | pbleaf _ => 1
  | pbleft t1 => tb_pb_leaf_count t1
  | pbright t1 => tb_pb_leaf_count t1
  | pbnode l r => tb_pb_leaf_count l + tb_pb_leaf_count r
  end.

Fixpoint tb_bt_node_count {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 0
  | node l r => 1 + tb_bt_node_count l + tb_bt_node_count r
  end.

Fixpoint tb_pb_node_count {A : Type} (t : pbtree A) : nat :=
  match t with
  | pbleaf _ => 0
  | pbleft t1 => tb_pb_node_count t1
  | pbright t1 => tb_pb_node_count t1
  | pbnode l r => 1 + tb_pb_node_count l + tb_pb_node_count r
  end.

Fixpoint tb_bt_size {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node l r => 1 + tb_bt_size l + tb_bt_size r
  end.

Fixpoint tb_pb_wrapper_count {A : Type} (t : pbtree A) : nat :=
  match t with
  | pbleaf _ => 0
  | pbleft t1 => 1 + tb_pb_wrapper_count t1
  | pbright t1 => 1 + tb_pb_wrapper_count t1
  | pbnode l r => tb_pb_wrapper_count l + tb_pb_wrapper_count r
  end.

Fixpoint tb_pb_size {A : Type} (t : pbtree A) : nat :=
  match t with
  | pbleaf _ => 1
  | pbleft t1 => 1 + tb_pb_size t1
  | pbright t1 => 1 + tb_pb_size t1
  | pbnode l r => 1 + tb_pb_size l + tb_pb_size r
  end.

Fixpoint tb_bt_height {A : Type} (t : btree A) : nat :=
  match t with
  | leaf _ => 1
  | node l r => 1 + Nat.max (tb_bt_height l) (tb_bt_height r)
  end.

Fixpoint tb_pb_height {A : Type} (t : pbtree A) : nat :=
  match t with
  | pbleaf _ => 1
  | pbleft t1 => 1 + tb_pb_height t1
  | pbright t1 => 1 + tb_pb_height t1
  | pbnode l r => 1 + Nat.max (tb_pb_height l) (tb_pb_height r)
  end.

Fixpoint tb_pb_core_height {A : Type} (t : pbtree A) : nat :=
  match t with
  | pbleaf _ => 1
  | pbleft t1 => tb_pb_core_height t1
  | pbright t1 => tb_pb_core_height t1
  | pbnode l r => 1 + Nat.max (tb_pb_core_height l) (tb_pb_core_height r)
  end.

Fixpoint tb_bt_leaf_list {A : Type} (t : btree A) : list A :=
  match t with
  | leaf x => [x]
  | node l r => tb_bt_leaf_list l ++ tb_bt_leaf_list r
  end.

Fixpoint tb_pb_leaf_list {A : Type} (t : pbtree A) : list A :=
  match t with
  | pbleaf x => [x]
  | pbleft t1 => tb_pb_leaf_list t1
  | pbright t1 => tb_pb_leaf_list t1
  | pbnode l r => tb_pb_leaf_list l ++ tb_pb_leaf_list r
  end.

Fixpoint tb_bt_map {A B : Type} (f : A -> B) (t : btree A) : btree B :=
  match t with
  | leaf x => leaf (f x)
  | node l r => node (tb_bt_map f l) (tb_bt_map f r)
  end.

Fixpoint tb_pb_map {A B : Type} (f : A -> B) (t : pbtree A) : pbtree B :=
  match t with
  | pbleaf x => pbleaf (f x)
  | pbleft t1 => pbleft (tb_pb_map f t1)
  | pbright t1 => pbright (tb_pb_map f t1)
  | pbnode l r => pbnode (tb_pb_map f l) (tb_pb_map f r)
  end.

Fixpoint tb_bt_fold {A B : Type}
  (f_leaf : A -> B) (f_node : B -> B -> B) (t : btree A) : B :=
  match t with
  | leaf x => f_leaf x
  | node l r => f_node (tb_bt_fold f_leaf f_node l) (tb_bt_fold f_leaf f_node r)
  end.

Fixpoint tb_pb_fold {A B : Type}
  (f_leaf : A -> B) (f_node : B -> B -> B) (t : pbtree A) : B :=
  match t with
  | pbleaf x => f_leaf x
  | pbleft t1 => tb_pb_fold f_leaf f_node t1
  | pbright t1 => tb_pb_fold f_leaf f_node t1
  | pbnode l r => f_node (tb_pb_fold f_leaf f_node l) (tb_pb_fold f_leaf f_node r)
  end.

Lemma to_btree_tb_normalize :
  forall (A : Type) (t : pbtree A),
    to_btree (tb_normalize t) = to_btree t.
Proof.
  intros A t.
  induction t as [x | t IH | t IH | l IHl r IHr]; simpl.
  - reflexivity.
  - exact IH.
  - exact IH.
  - rewrite IHl, IHr. reflexivity.
Qed.

Lemma tb_of_btree_to_btree_eq_normalize :
  forall (A : Type) (t : pbtree A),
    tb_of_btree (to_btree t) = tb_normalize t.
Proof.
  intros A t.
  induction t as [x | t IH | t IH | l IHl r IHr]; simpl.
  - reflexivity.
  - exact IH.
  - exact IH.
  - rewrite IHl, IHr. reflexivity.
Qed.

Lemma tb_normalize_complete :
  forall (A : Type) (s t : pbtree A),
    to_btree s = to_btree t ->
    tb_normalize s = tb_normalize t.
Proof.
  intros A s t H.
  rewrite <- (tb_of_btree_to_btree_eq_normalize A s).
  rewrite <- (tb_of_btree_to_btree_eq_normalize A t).
  now rewrite H.
Qed.

Lemma tb_normalize_sound :
  forall (A : Type) (s t : pbtree A),
    tb_normalize s = tb_normalize t ->
    to_btree s = to_btree t.
Proof.
  intros A s t H.
  rewrite <- (to_btree_tb_normalize A s).
  rewrite <- (to_btree_tb_normalize A t).
  now rewrite H.
Qed.


(* Extracted target lemma. *)
Theorem tb_normalize_iff_to_btree_eq :
  forall (A : Type) (s t : pbtree A),
    tb_normalize s = tb_normalize t <-> to_btree s = to_btree t.
Proof.
  intros A s t.
  split.
  - apply tb_normalize_sound.
  - apply tb_normalize_complete.
Qed.

End CoqLoad_6dd97dad5001.
