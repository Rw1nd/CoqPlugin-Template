(* Source: extracted_lemmas-gpt/VFA/VFA_11_Priqueue.v
   Target lemma: Abs_functional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0ad7eba1f67a.
From VFA Require Import Perm.

Require Import Coq.Lists.List.

Require Import Coq.Arith.Arith.

Require Import Coq.Arith.PeanoNat.

Require Import Coq.Sorting.Permutation.

Require Import Lia.

Import ListNotations.

Definition key := nat.

Definition priqueue := list key.

Definition priq (p : priqueue) := True.

Inductive Abs' : priqueue -> list key -> Prop :=
| Abs_intro : forall p, Abs' p p.

Definition Abs := Abs'.

Definition empty : priqueue := nil.

Definition insert (k : key) (p : priqueue) := k :: p.

Fixpoint select (i : nat) (l : list nat) : nat * list nat :=
  match l with
  | nil => (i, nil)
  | h :: t =>
      if i >=? h
      then let (j, l') := select i t in (j, h :: l')
      else let (j, l') := select h t in (j, i :: l')
  end.

Definition delete_max (p : priqueue) :=
  match p with
  | i :: p' => Some (select i p')
  | nil => None
  end.

Definition merge (p q : priqueue) : priqueue := p ++ q.

Lemma Abs_inv : forall p l, Abs p l -> l = p.
Proof.
  intros p l H. inversion H. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma Abs_functional : forall p l1 l2, Abs p l1 -> Abs p l2 -> l1 = l2.
Proof.
  intros p l1 l2 H1 H2.
  apply Abs_inv in H1.
  apply Abs_inv in H2.
  subst. reflexivity.
Qed.

End CoqLoad_0ad7eba1f67a.
