(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: merge_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33f136c94e4f.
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

Lemma merge_nil_l :
  forall l,
    merge [] l = l.
Proof.
  induction l as [|a l IH]; unfold merge; simpl; try reflexivity.
Qed.

Lemma merge_nil_r :
  forall l,
    merge l [] = l.
Proof.
  induction l as [|a l IH]; unfold merge; simpl; reflexivity.
Qed.

Lemma merge_cons_cons :
  forall a1 l1 a2 l2,
    merge (a1 :: l1) (a2 :: l2) =
    if a1 <=? a2
    then a1 :: merge l1 (a2 :: l2)
    else a2 :: merge (a1 :: l1) l2.
Proof.
  intros a1 l1 a2 l2. simpl. reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma merge_length :
  forall l1 l2,
    length (merge l1 l2) = length l1 + length l2.
Proof.
  induction l1 as [|a1 l1' IH1]; intro l2.
  - (* l1 = [] *) rewrite merge_nil_l. simpl. lia.
  - induction l2 as [|a2 l2' IH2].
    + (* l2 = [] *) rewrite merge_nil_r. simpl. lia.
    + destruct (a1 <=? a2) eqn:Hcmp.
      * rewrite merge_cons_cons.
        rewrite Hcmp.
        rewrite length_cons.
        rewrite IH1.
        simpl.
        lia.
      * rewrite merge_cons_cons.
        rewrite Hcmp.
        rewrite length_cons.
        rewrite IH2.
        simpl.
        lia.
Qed.

End CoqLoad_33f136c94e4f.
