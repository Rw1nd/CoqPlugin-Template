(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_find_max'_ge_current
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e268b3ae7c44.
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
Lemma binom_find_max'_ge_current :
  forall current q,
    current <= find_max' current q.
Proof.
  intros current q.
  generalize dependent current.
  induction q as [|t q' IH]; intros current; simpl.
  - lia.
  - destruct t as [x l r|].
    + destruct (x >? current) eqn:E.
      * unfold gtb in E.
        apply Nat.ltb_lt in E.
        pose proof (IH x).
        lia.
      * apply IH.
    + apply IH.
Qed.

End CoqLoad_e268b3ae7c44.
