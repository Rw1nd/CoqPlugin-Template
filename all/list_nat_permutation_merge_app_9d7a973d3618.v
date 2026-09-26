(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: merge_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d7a973d3618.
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

Lemma perm_move_head_after_prefix :
  forall (A : Type) (x : A) (l1 l2 : list A),
    Permutation (x :: (l1 ++ l2)) (l1 ++ x :: l2).
Proof.
  intros A x l1.
  induction l1 as [|a l1 IH]; intros l2.
  - simpl. apply Permutation_refl.
  - simpl. eapply perm_trans.
    + apply perm_swap.
    + apply perm_skip. apply IH.
Qed.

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
Lemma merge_perm :
  forall l1 l2,
    Permutation (merge l1 l2) (l1 ++ l2).
Proof.
  induction l1 as [|a1 l1' IH1]; intro l2.
  - rewrite merge_nil_l. simpl. apply Permutation_refl.
  - induction l2 as [|a2 l2' IH2].
    + rewrite merge_nil_r. rewrite app_nil_r. apply Permutation_refl.
    + destruct (a1 <=? a2) eqn:Hcmp.
      * rewrite merge_cons_cons. rewrite Hcmp. simpl.
        apply perm_skip. apply IH1.
      * rewrite merge_cons_cons. rewrite Hcmp. simpl.
        eapply perm_trans.
        -- apply perm_skip. apply IH2.
        -- apply (perm_move_head_after_prefix nat a2 (a1 :: l1') l2').
Qed.

End CoqLoad_9d7a973d3618.
