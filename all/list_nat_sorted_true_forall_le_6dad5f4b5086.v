(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: sorted_all_tail
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6dad5f4b5086.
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

Lemma Forall_impl_local :
  forall (A : Type) (P Q : A -> Prop) (l : list A),
    (forall x, P x -> Q x) ->
    Forall P l ->
    Forall Q l.
Proof.
  intros A P Q l HPQ Hall.
  induction Hall.
  - constructor.
  - constructor; auto.
Qed.

Lemma Forall_le_trans :
  forall x y l,
    x <= y ->
    Forall (fun z => y <= z) l ->
    Forall (fun z => x <= z) l.
Proof.
  intros x y l Hxy Hall.
  apply (Forall_impl_local nat
                            (fun z => y <= z)
                            (fun z => x <= z)
                            l).
  - intros z Hyz. lia.
  - exact Hall.
Qed.


(* Extracted target lemma. *)
Lemma sorted_all_tail :
  forall l,
    sorted l ->
    match l with
    | [] => True
    | x :: l' => Forall (fun y => x <= y) l'
    end.
Proof.
  intros l Hsorted.
  induction Hsorted as [|x|x y l Hxy Hs IH].
  - exact I.
  - constructor.
  - simpl. constructor.
    + exact Hxy.
    + eapply Forall_le_trans.
      * exact Hxy.
      * exact IH.
Qed.

End CoqLoad_6dad5f4b5086.
