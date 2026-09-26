(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_Permutation_app_comm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf734e211f22.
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

Lemma binom_Permutation_middle :
  forall (A : Type) (a : A) l1 l2,
    Permutation (a :: l1 ++ l2) (l1 ++ a :: l2).
Proof.
  intros A a l1.
  induction l1 as [|x l1 IH]; intros l2; simpl.
  - apply Permutation_refl.
  - eapply perm_trans.
    + apply perm_swap.
    + apply perm_skip. apply IH.
Qed.


(* Extracted target lemma. *)
Lemma binom_Permutation_app_comm :
  forall (A : Type) (l1 l2 : list A),
    Permutation (l1 ++ l2) (l2 ++ l1).
Proof.
  intros A l1.
  induction l1 as [|x l1 IH]; intros l2; simpl.
  - rewrite app_nil_r. apply Permutation_refl.
  - eapply perm_trans.
    + apply perm_skip. apply IH.
    + apply binom_Permutation_middle.
Qed.

End CoqLoad_bf734e211f22.
