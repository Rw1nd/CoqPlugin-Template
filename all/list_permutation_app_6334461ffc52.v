(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_Permutation_app2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6334461ffc52.
From Stdlib Require Import Strings.String.

From VFA Require Import Perm.

From VFA Require Import Priqueue.

From VFA Require Import Binom.

From Stdlib Require Import Lists.List Arith.PeanoNat Lia.

Import ListNotations.

Import BinomQueue.

Fixpoint binom_tree_keys (t : tree) : list key :=
  match t with
  | Node x l r => x :: binom_tree_keys l ++ binom_tree_keys r
  | Leaf => []
  end.

Fixpoint binom_queue_keys (q : priqueue) : list key :=
  match q with
  | [] => []
  | t :: q' => binom_tree_keys t ++ binom_queue_keys q'
  end.

Fixpoint binom_roots (q : priqueue) : list key :=
  match q with
  | [] => []
  | Node x _ _ :: q' => x :: binom_roots q'
  | Leaf :: q' => binom_roots q'
  end.

Lemma binom_Permutation_app_tail :
  forall (A : Type) (l l' t : list A),
    Permutation l l' ->
    Permutation (l ++ t) (l' ++ t).
Proof.
  intros A l l' t Hperm.
  induction Hperm; simpl.
  - apply Permutation_refl.
  - apply perm_skip. exact IHHperm.
  - apply perm_swap.
  - eapply perm_trans; eauto.
Qed.

Lemma binom_Permutation_app_head :
  forall (A : Type) (t l l' : list A),
    Permutation l l' ->
    Permutation (t ++ l) (t ++ l').
Proof.
  intros A t.
  induction t as [|x t IH]; intros l l' Hperm; simpl.
  - exact Hperm.
  - apply perm_skip. apply IH. exact Hperm.
Qed.


(* Extracted target lemma. *)
Lemma binom_Permutation_app2 :
  forall (A : Type) (l1 l1' l2 l2' : list A),
    Permutation l1 l1' ->
    Permutation l2 l2' ->
    Permutation (l1 ++ l2) (l1' ++ l2').
Proof.
  intros A l1 l1' l2 l2' H1 H2.
  eapply perm_trans.
  - apply binom_Permutation_app_tail. exact H1.
  - apply binom_Permutation_app_head. exact H2.
Qed.

End CoqLoad_6334461ffc52.
