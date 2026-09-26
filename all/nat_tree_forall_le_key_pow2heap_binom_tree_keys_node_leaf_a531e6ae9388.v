(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_pow2heap_tree_keys_upper_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a531e6ae9388.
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

Lemma binom_pow2heap'_tree_keys_upper_bound :
  forall n m t,
    pow2heap' n m t ->
    Forall (fun x => x <= m) (binom_tree_keys t).
Admitted.


(* Extracted target lemma. *)
Lemma binom_pow2heap_tree_keys_upper_bound :
  forall n x t1,
    pow2heap n (Node x t1 Leaf) ->
    Forall (fun y => y <= x) (binom_tree_keys (Node x t1 Leaf)).
Proof.
  intros n x t1 H.
  unfold pow2heap in H.
  simpl.
  rewrite app_nil_r.
  constructor.
  - lia.
  - apply (binom_pow2heap'_tree_keys_upper_bound n x t1). exact H.
Qed.

End CoqLoad_a531e6ae9388.
