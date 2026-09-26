(* Source: extracted_lemmas-gpt/Huffman/Huffman_21_theories_Prod2List.v
   Target lemma: huff_prod2list_singleton_node_expand_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c900ea751f2d.
From Coq Require Import ArithRing Sorting.Permutation.

From Huffman Require Export WeightTree Ordered.

From Coq Require Import Lists.List.

Section HuffmanProd2ListLemmas.

Variable A : Type.

Variable f : A -> nat.

Fixpoint huff_nat_list_sum (l : list nat) : nat :=
  match l with
  | nil => 0
  | x :: l' => x + huff_nat_list_sum l'
  end.

Lemma huff_fold_left_plus_nat_list_sum_eq :
  forall l a,
    fold_left plus l a = a + huff_nat_list_sum l.
Proof.
  induction l as [|x l IH]; intros a; simpl.
  - rewrite Nat.add_0_r. reflexivity.
  - rewrite IH. ring.
Qed.

Definition huff_cost_at_depth (a : nat) (t : btree A) : nat :=
  a * sum_leaves f t + weight_tree f t.

Definition huff_prod2list_gen
  (g : A -> nat) (l1 : list nat) (l2 : list (btree A)) : nat :=
  fold_left plus
    (map2 (fun a b => a * sum_leaves g b + weight_tree g b) l1 l2) 0.

Let prod2list := huff_prod2list_gen f.

Lemma huff_prod2list_gen_as_sum_eq :
  forall g l1 l2,
    huff_prod2list_gen g l1 l2 =
    huff_nat_list_sum
      (map2 (fun a b => a * sum_leaves g b + weight_tree g b) l1 l2).
Proof.
  intros g l1 l2.
  unfold huff_prod2list_gen.
  rewrite huff_fold_left_plus_nat_list_sum_eq.
  simpl.
  ring.
Qed.

Lemma huff_prod2list_gen_cons_cons_eq :
  forall g a l1 t l2,
    huff_prod2list_gen g (a :: l1) (t :: l2) =
    a * sum_leaves g t + weight_tree g t + huff_prod2list_gen g l1 l2.
Proof.
  intros g a l1 t l2.
  rewrite huff_prod2list_gen_as_sum_eq.
  rewrite huff_prod2list_gen_as_sum_eq.
  simpl.
  reflexivity.
Qed.

Lemma huff_prod2list_cons_cons_eq :
  forall a l1 t l2,
    prod2list (a :: l1) (t :: l2) =
    a * sum_leaves f t + weight_tree f t + prod2list l1 l2.
Proof.
  intros a l1 t l2.
  unfold prod2list.
  apply huff_prod2list_gen_cons_cons_eq.
Qed.

Fixpoint huff_le_nat_list (l1 l2 : list nat) : Prop :=
  match l1, l2 with
  | nil, nil => True
  | a :: l1', b :: l2' => a <= b /\ huff_le_nat_list l1' l2'
  | _, _ => False
  end.

Fixpoint huff_paired_leaf_sums (l1 : list nat) (l2 : list (btree A)) : nat :=
  match l1, l2 with
  | _ :: l1', t :: l2' => sum_leaves f t + huff_paired_leaf_sums l1' l2'
  | _, _ => 0
  end.

Fixpoint huff_paired_weight_trees (l1 : list nat) (l2 : list (btree A)) : nat :=
  match l1, l2 with
  | _ :: l1', t :: l2' => weight_tree f t + huff_paired_weight_trees l1' l2'
  | _, _ => 0
  end.

Fixpoint huff_succ_list (l : list nat) : list nat :=
  match l with
  | nil => nil
  | a :: l' => S a :: huff_succ_list l'
  end.

Lemma huff_prod2list_expand_node_eq :
  forall a l1 t1 t2 l2,
    prod2list (a :: l1) (node t1 t2 :: l2) =
    prod2list (S a :: S a :: l1) (t1 :: t2 :: l2).
Proof.
  intros a l1 t1 t2 l2.
  rewrite huff_prod2list_cons_cons_eq.
  rewrite huff_prod2list_cons_cons_eq.
  rewrite huff_prod2list_cons_cons_eq.
  simpl.
  ring.
Qed.


(* Extracted target lemma. *)
Lemma huff_prod2list_singleton_node_expand_eq :
  forall a t1 t2,
    prod2list (a :: nil) (node t1 t2 :: nil) =
    prod2list (S a :: S a :: nil) (t1 :: t2 :: nil).
Proof.
  intros a t1 t2.
  apply huff_prod2list_expand_node_eq.
Qed.

End HuffmanProd2ListLemmas.
End CoqLoad_c900ea751f2d.
