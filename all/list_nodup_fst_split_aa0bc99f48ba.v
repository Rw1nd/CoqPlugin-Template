(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: split_NoDup_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_aa0bc99f48ba.
From VFA Require Import Perm.

From VFA Require Import Sort.

From Stdlib Require Import Recdef.

From Stdlib Require Import List Lia Arith Bool PeanoNat.

Import ListNotations.

Definition list_ind2_principle :=
  forall (A : Type) (P : list A -> Prop),
    P [] ->
    (forall a : A, P [a]) ->
    (forall (a b : A) (l : list A), P l -> P (a :: b :: l)) ->
    forall l : list A, P l.

Fixpoint split {X : Type} (l : list X) : list X * list X :=
  match l with
  | [] => ([], [])
  | [x] => ([x], [])
  | x1 :: x2 :: l' =>
      let (l1, l2) := split l' in
      (x1 :: l1, x2 :: l2)
  end.

Definition list_ind2 :
  forall (A : Type) (P : list A -> Prop),
    P [] ->
    (forall a : A, P [a]) ->
    (forall (a b : A) (l : list A), P l -> P (a :: b :: l)) ->
    forall l : list A, P l :=
  fun (A : Type) (P : list A -> Prop)
      (Hnil : P [])
      (Hsingle : forall a : A, P [a])
      (Hstep : forall (a b : A) (l : list A), P l -> P (a :: b :: l)) =>
    fix IH (l : list A) : P l :=
      match l with
      | [] => Hnil
      | [x] => Hsingle x
      | x :: y :: l' => Hstep x y l' (IH l')
      end.

Fixpoint merge (l1 l2 : list nat) {struct l1} : list nat :=
  let fix merge_aux (l2 : list nat) : list nat :=
      match l1, l2 with
      | [], _ => l2
      | _, [] => l1
      | a1 :: l1', a2 :: l2' =>
          if a1 <=? a2 then a1 :: merge l1' l2
          else a2 :: merge_aux l2'
      end
  in merge_aux l2.

Lemma split_in_iff :
  forall (X : Type) (x : X) (l : list X),
    In x l <-> In x (fst (split l)) \/ In x (snd (split l)).
Proof.
  intros X x.
  apply (list_ind2 X
           (fun l => In x l <-> In x (fst (split l)) \/ In x (snd (split l)))).
  - simpl. tauto.
  - intros a. simpl. tauto.
  - intros a b l IH. simpl.
    destruct (split l) as [l1 l2] eqn:Es. simpl in *.
    rewrite IH. tauto.
Qed.


(* Extracted target lemma. *)
Lemma split_NoDup_fst :
  forall (X : Type) (l : list X),
    NoDup l ->
    NoDup (fst (split l)).
Proof.
  intros X.
  apply (list_ind2 X
           (fun l => NoDup l -> NoDup (fst (split l)))).
  - intros Hnd. simpl. constructor.
  - intros a Hnd. simpl. exact Hnd.
  - intros a b l IH Hnd.
    inversion Hnd as [|? ? Hnotin_a Hnd_bl]; subst.
    inversion Hnd_bl as [|? ? Hnotin_b Hnd_l]; subst.
    simpl.
    destruct (split l) as [l1 l2] eqn:Es. simpl.
    constructor.
    + intro Hin.
      apply Hnotin_a.
      right.
      apply (proj2 (split_in_iff X a l)).
      left.
      rewrite Es. simpl.
      exact Hin.
    + apply IH.
      exact Hnd_l.
Qed.

End CoqLoad_aa0bc99f48ba.
