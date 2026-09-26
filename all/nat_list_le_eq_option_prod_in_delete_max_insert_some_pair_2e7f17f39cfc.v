(* Source: extracted_lemmas-gpt/VFA/VFA_11_Priqueue.v
   Target lemma: delete_max_insert_when_new_is_max_pointwise
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2e7f17f39cfc.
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

Lemma select_keeps_max :
  forall i l,
    Forall (fun x => x <= i) l ->
    select i l = (i, l).
Proof.
  induction l as [|h t IH]; intros HForall.
  - reflexivity.
  - inversion HForall as [|? ? Hh Ht]; subst.
    simpl.
    assert ((i >=? h) = true) as Hcmp.
    { apply Nat.leb_le. lia. }
    rewrite Hcmp.
    rewrite (IH Ht).
    reflexivity.
Qed.

Lemma delete_max_insert_when_new_is_max :
  forall k p,
    Forall (fun x => x <= k) p ->
    delete_max (insert k p) = Some (k, p).
Proof.
  intros k p HForall.
  simpl.
  rewrite select_keeps_max; auto.
Qed.


(* Extracted target lemma. *)
Lemma delete_max_insert_when_new_is_max_pointwise :
  forall k p,
    (forall x, In x p -> x <= k) ->
    delete_max (insert k p) = Some (k, p).
Proof.
  intros k p H.
  apply delete_max_insert_when_new_is_max.
  apply Forall_forall.
  exact H.
Qed.

End CoqLoad_2e7f17f39cfc.
