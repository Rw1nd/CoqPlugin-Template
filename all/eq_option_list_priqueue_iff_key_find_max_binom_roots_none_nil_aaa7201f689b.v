(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_find_max_None_iff_roots_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aaa7201f689b.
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
Lemma binom_find_max_None_iff_roots_nil :
  forall q,
    find_max q = None <-> binom_roots q = [].
Proof.
  induction q as [|t q' IH]; simpl.
  - split; reflexivity.
  - destruct t as [x l r|].
    + split; intros H; discriminate.
    + exact IH.
Qed.

End CoqLoad_aaa7201f689b.
