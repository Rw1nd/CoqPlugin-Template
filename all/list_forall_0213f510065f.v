(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_Forall_weaken
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0213f510065f.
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
Lemma binom_Forall_weaken :
  forall (A : Type) (P Q : A -> Prop) l,
    (forall x, P x -> Q x) ->
    Forall P l ->
    Forall Q l.
Proof.
  intros A P Q l HPQ Hfor.
  induction Hfor; constructor; auto.
Qed.

End CoqLoad_0213f510065f.
