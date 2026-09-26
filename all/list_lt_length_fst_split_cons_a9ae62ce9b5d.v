(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: split_fst_strict
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a9ae62ce9b5d.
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

Lemma split_length_sum :
  forall (X : Type) (l : list X),
    length (fst (split l)) + length (snd (split l)) = length l.
Proof.
  intros X.
  apply (list_ind2 X
           (fun l => length (fst (split l)) + length (snd (split l)) = length l)).
  - simpl. reflexivity.
  - intros a. simpl. reflexivity.
  - intros a b l IH. simpl.
    destruct (split l) as [l1 l2] eqn:Es. simpl in *.
    lia.
Qed.

Corollary split_length_fst_le_input :
  forall (X : Type) (l : list X),
    length (fst (split l)) <= length l.
Proof.
  intros X l.
  pose proof (split_length_sum X l) as H.
  lia.
Qed.


(* Extracted target lemma. *)
Lemma split_fst_strict :
  forall (X : Type) (x1 x2 : X) (l : list X),
    length (fst (split (x1 :: x2 :: l))) < length (x1 :: x2 :: l).
Proof.
  intros X x1 x2 l. simpl.
  destruct (split l) as [l1 l2] eqn:Es. simpl.
  pose proof (split_length_fst_le_input X l) as H.
  rewrite Es in H. simpl in H.
  lia.
Qed.

End CoqLoad_a9ae62ce9b5d.
