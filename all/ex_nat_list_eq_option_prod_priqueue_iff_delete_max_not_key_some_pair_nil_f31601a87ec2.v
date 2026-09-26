(* Source: extracted_lemmas-gpt/VFA/VFA_11_Priqueue.v
   Target lemma: delete_max_some_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f31601a87ec2.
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

Lemma delete_max_nonempty_exists :
  forall p, p <> [] -> exists m p', delete_max p = Some (m, p').
Proof.
  intros p Hneq.
  destruct p as [|a t].
  - exfalso. apply Hneq. reflexivity.
  - simpl. destruct (select a t) as [m p'] eqn:Hsel.
    exists m. exists p'. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma delete_max_some_iff :
  forall p, (exists m p', delete_max p = Some (m, p')) <-> p <> [].
Proof.
  intros p. split.
  - intros [m [p' Hdel]] Heq.
    subst. simpl in Hdel. discriminate Hdel.
  - apply delete_max_nonempty_exists.
Qed.

End CoqLoad_f31601a87ec2.
