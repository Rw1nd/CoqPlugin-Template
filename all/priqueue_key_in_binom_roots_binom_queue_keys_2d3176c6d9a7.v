(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_roots_in_queue_keys
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2d3176c6d9a7.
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


(* Extracted target lemma. *)
Lemma binom_roots_in_queue_keys :
  forall q x,
    In x (binom_roots q) ->
    In x (binom_queue_keys q).
Proof.
  induction q as [|t q' IH]; intros x H; simpl in *.
  - contradiction.
  - destruct t as [y l r|].
    + destruct H as [H | H].
      * subst.
        apply in_app_iff. left.
        simpl. left. reflexivity.
      * apply in_app_iff. right.
        apply IH. exact H.
    + apply IH. exact H.
Qed.

End CoqLoad_2d3176c6d9a7.
