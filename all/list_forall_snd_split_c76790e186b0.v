(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: split_Forall_snd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c76790e186b0.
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


(* Extracted target lemma. *)
Lemma split_Forall_snd :
  forall (X : Type) (P : X -> Prop) (l : list X),
    Forall P l ->
    Forall P (snd (split l)).
Proof.
  intros X P.
  apply (list_ind2 X
           (fun l => Forall P l -> Forall P (snd (split l)))).
  - intros Hfor. simpl. constructor.
  - intros a Hfor. simpl. constructor.
  - intros a b l IH Hfor.
    inversion Hfor as [|? ? Ha Hrest]; subst.
    inversion Hrest as [|? ? Hb Htl]; subst.
    simpl.
    destruct (split l) as [l1 l2] eqn:Es. simpl.
    constructor.
    + exact Hb.
    + specialize (IH Htl).
      exact IH.
Qed.

End CoqLoad_c76790e186b0.
