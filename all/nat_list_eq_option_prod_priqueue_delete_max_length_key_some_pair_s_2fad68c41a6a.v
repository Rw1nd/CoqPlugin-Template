(* Source: extracted_lemmas-gpt/VFA/VFA_11_Priqueue.v
   Target lemma: delete_max_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2fad68c41a6a.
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

Lemma select_length :
  forall i l j l', select i l = (j, l') -> length l' = length l.
Proof.
  intros i l j l' Hsel.
  revert i j l' Hsel.
  induction l as [|h t IH]; intros i j l' Hsel.
  - simpl in Hsel. inversion Hsel. reflexivity.
  - simpl in Hsel. destruct (i >=? h) eqn:Hcmp.
    + destruct (select i t) as [j0 l0] eqn:Hs.
      inversion Hsel; subst.
      simpl. f_equal.
      specialize (IH i j l0 Hs).
      exact IH.
    + destruct (select h t) as [j0 l0] eqn:Hs.
      inversion Hsel; subst.
      simpl. f_equal.
      specialize (IH h j l0 Hs).
      exact IH.
Qed.


(* Extracted target lemma. *)
Lemma delete_max_length :
  forall p m p',
    delete_max p = Some (m, p') ->
    S (length p') = length p.
Proof.
  intros p m p' Hdel.
  destruct p as [|i t].
  - simpl in Hdel. discriminate Hdel.
  - simpl in Hdel. inversion Hdel; subst.
    simpl. f_equal. eapply select_length; eauto.
Qed.

End CoqLoad_2fad68c41a6a.
