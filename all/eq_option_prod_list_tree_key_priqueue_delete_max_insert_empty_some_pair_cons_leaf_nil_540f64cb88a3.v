(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_delete_max_insert_empty
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_540f64cb88a3.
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

Lemma binom_insert_empty :
  forall x,
    insert x empty = [Node x Leaf Leaf].
Proof.
  reflexivity.
Qed.

Lemma binom_delete_max_singleton :
  forall x,
    delete_max [Node x Leaf Leaf] = Some (x, [Leaf]).
Proof.
  intros x.
  unfold delete_max.
  simpl.
  destruct (x >? x) eqn:E.
  - unfold gtb in E.
    apply Nat.ltb_lt in E.
    lia.
  - reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma binom_delete_max_insert_empty :
  forall x,
    delete_max (insert x empty) = Some (x, [Leaf]).
Proof.
  intros x.
  rewrite binom_insert_empty.
  apply binom_delete_max_singleton.
Qed.

End CoqLoad_540f64cb88a3.
