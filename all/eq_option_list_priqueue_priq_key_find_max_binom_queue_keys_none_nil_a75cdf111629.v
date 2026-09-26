(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_find_max_None_queue_keys_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a75cdf111629.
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

Lemma binom_priq_roots_nil_queue_keys_nil :
  forall i q,
    priq' i q ->
    binom_roots q = [] ->
    binom_queue_keys q = [].
Admitted.


(* Extracted target lemma. *)
(*Proof.
  intros i q Hpriq Hroots.
  induction q as [|t q' IH]; simpl in *.
  - reflexivity.
  - destruct t as [x l r|].
    + discriminate Hroots.
    + destruct Hpriq as [Hslot Htail].
      destruct Hslot as [Hleaf|Hpow].
      * apply IH with (i := S i); assumption.
      * contradiction.
Qed.*)

Lemma binom_find_max_None_queue_keys_nil :
  forall q,
    priq q ->
    find_max q = None ->
    binom_queue_keys q = [].
Proof.
  intros q Hpr Hnone.
  apply (binom_priq_roots_nil_queue_keys_nil 0 q Hpr).
  apply (proj1 (binom_find_max_None_iff_roots_nil q)).
  exact Hnone.
Qed.

End CoqLoad_a75cdf111629.
