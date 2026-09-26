(* Source: extracted_lemmas-gpt/VFA/VFA_15_Binom.v
   Target lemma: binom_Forall_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0f19b5061f91.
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
Lemma binom_Forall_perm :
  forall (A : Type) (P : A -> Prop) l l',
    Permutation l l' ->
    Forall P l ->
    Forall P l'.
Proof.
  intros A P l l' Hperm.
  induction Hperm as [|a l l' Hperm IH|a b l|l l' l'' H1 IH1 H2 IH2];
    intros Hfor.
  - exact Hfor.
  - inversion Hfor as [|? ? Ha Hrest]; subst.
    constructor; auto.
  - inversion Hfor as [|? ? Ha Hrest]; subst.
    inversion Hrest as [|? ? Hb Htail]; subst.
    constructor; [exact Hb|].
    constructor; [exact Ha|exact Htail].
  - apply IH2. apply IH1. exact Hfor.
Qed.

End CoqLoad_0f19b5061f91.
