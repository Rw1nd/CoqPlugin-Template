(* Source: extracted_lemmas-gpt/VFA/VFA_11_Priqueue.v
   Target lemma: delete_max_remainder_forall_le
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d0a6c2f88357.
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

Lemma select_perm :
  forall i l j l', select i l = (j, l') -> Permutation (i :: l) (j :: l').
Proof.
  intros i l j l' Hsel.
  revert i j l' Hsel.
  induction l as [|h t IH]; intros i j l' Hsel.
  - simpl in Hsel. inversion Hsel; subst. apply Permutation_refl.
  - simpl in Hsel. destruct (i >=? h) eqn:Hcmp.
    + destruct (select i t) as [j0 l0] eqn:Hs.
      pose proof (IH i j0 l0 Hs) as Hperm.
      inversion Hsel; subst.
      eapply perm_trans.
      * apply perm_swap.
      * eapply perm_trans.
        -- apply perm_skip. exact Hperm.
        -- apply perm_swap.
    + destruct (select h t) as [j0 l0] eqn:Hs.
      pose proof (IH h j0 l0 Hs) as Hperm.
      inversion Hsel; subst.
      eapply perm_trans.
      * apply perm_skip. exact Hperm.
      * apply perm_swap.
Qed.

Lemma select_contents_iff :
  forall i l j l' x,
    select i l = (j, l') ->
    In x (j :: l') <-> In x (i :: l).
Proof.
  intros i l j l' x Hsel.
  split; intro HIn.
  - eapply Permutation_in.
    + apply Permutation_sym. eapply select_perm. exact Hsel.
    + exact HIn.
  - eapply Permutation_in.
    + eapply select_perm. exact Hsel.
    + exact HIn.
Qed.

Lemma select_remainder_in :
  forall i l j l' x,
    select i l = (j, l') ->
    In x l' ->
    In x (i :: l).
Proof.
  intros i l j l' x Hsel HIn.
  destruct (select_contents_iff i l j l' x Hsel) as [H1 H2].
  apply H1. right. exact HIn.
Qed.

Lemma select_forall_le :
  forall i l j l',
    select i l = (j, l') ->
    Forall (fun x => x <= j) (i :: l).
Proof.
  intros i l j l' Hsel.
  revert i j l' Hsel.
  induction l as [|h t IH]; intros i j l' Hsel.
  - simpl in Hsel. inversion Hsel; subst.
    constructor.
    + lia.
    + constructor.
  - simpl in Hsel. destruct (i >=? h) eqn:Hcmp.
    + destruct (select i t) as [j0 l0] eqn:Hs.
      pose proof (IH i j0 l0 Hs) as Hall.
      inversion Hsel; subst.
      inversion Hall as [|? ? Hi Ht]; subst.
      apply Nat.leb_le in Hcmp.
      constructor.
      * exact Hi.
      * constructor.
        -- lia.
        -- exact Ht.
    + destruct (select h t) as [j0 l0] eqn:Hs.
      pose proof (IH h j0 l0 Hs) as Hall.
      inversion Hsel; subst.
      inversion Hall as [|? ? Hh Ht]; subst.
      apply Nat.leb_gt in Hcmp.
      constructor.
      * lia.
      * constructor.
        -- exact Hh.
        -- exact Ht.
Qed.

Lemma delete_max_remainder_in :
  forall p m p' x,
    delete_max p = Some (m, p') ->
    In x p' ->
    In x p.
Proof.
  intros p m p' x Hdel HIn.
  destruct p as [|i t].
  - simpl in Hdel. discriminate Hdel.
  - simpl in Hdel. inversion Hdel; subst.
    eapply select_remainder_in; eauto.
Qed.

Lemma delete_max_forall_le :
  forall p m p',
    delete_max p = Some (m, p') ->
    Forall (fun x => x <= m) p.
Proof.
  intros p m p' Hdel.
  destruct p as [|i t].
  - simpl in Hdel. discriminate Hdel.
  - simpl in Hdel. inversion Hdel; subst.
    eapply select_forall_le; eauto.
Qed.

Lemma delete_max_upper_bound :
  forall p m p' x,
    delete_max p = Some (m, p') ->
    In x p ->
    x <= m.
Proof.
  intros p m p' x Hdel HIn.
  pose proof (delete_max_forall_le p m p' Hdel) as Hall.
  destruct (Forall_forall (fun x => x <= m) p) as [HallImp _].
  exact (HallImp Hall x HIn).
Qed.

Lemma delete_max_remainder_le :
  forall p m p' x,
    delete_max p = Some (m, p') ->
    In x p' ->
    x <= m.
Proof.
  intros p m p' x Hdel HIn.
  eapply delete_max_upper_bound; eauto.
  eapply delete_max_remainder_in; eauto.
Qed.


(* Extracted target lemma. *)
Lemma delete_max_remainder_forall_le :
  forall p m p',
    delete_max p = Some (m, p') ->
    Forall (fun x => x <= m) p'.
Proof.
  intros p m p' Hdel.
  apply Forall_forall. intros x HIn.
  eapply delete_max_remainder_le; eauto.
Qed.

End CoqLoad_d0a6c2f88357.
