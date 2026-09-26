(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: merge_in_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_93dff573e290.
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

Lemma merge_in_iff :
  forall x l1 l2,
    In x (merge l1 l2) <-> In x l1 \/ In x l2.
Proof.
  intros x l1.
  induction l1 as [|a1 l1' IH1]; intros l2.
  - rewrite merge_nil_l. simpl. tauto.
  - induction l2 as [|a2 l2' IH2].
    + rewrite merge_nil_r. simpl. tauto.
    + destruct (a1 <=? a2) eqn:Hcmp.
      * rewrite merge_cons_cons. rewrite Hcmp. simpl.
        split; intro Hin.
        -- simpl in Hin.
           destruct Hin as [Hx | HinM].
           ++ left. simpl. left. exact Hx.
           ++ (* HinM : In x (merge l1' (a2 :: l2')) *)
              apply (proj1 (IH1 (a2 :: l2'))) in HinM.
              destruct HinM as [Hin1 | Hin2].
              ** left. simpl. right. exact Hin1.
              ** right. exact Hin2.
        -- simpl in Hin.
           destruct Hin as [Hin1 | Hin2].
           ++ (* Hin1 : In x (a1 :: l1') *)
              simpl in Hin1.
              destruct Hin1 as [Hx | Hin1'].
              ** left. exact Hx.
              ** right. apply (proj2 (IH1 (a2 :: l2'))). left. exact Hin1'.
           ++ (* Hin2 : In x (a2 :: l2') *)
              right. apply (proj2 (IH1 (a2 :: l2'))). right. exact Hin2.
      * rewrite merge_cons_cons. rewrite Hcmp. simpl.
        split; intro Hin.
        -- simpl in Hin.
           destruct Hin as [Hx | HinM].
           ++ right. simpl. left. exact Hx.
           ++ (* HinM : In x (merge (a1 :: l1') l2') *)
              apply (proj1 IH2) in HinM.
              destruct HinM as [Hin1 | Hin2].
              ** left. exact Hin1.
              ** right. simpl. right. exact Hin2.
        -- simpl in Hin.
           destruct Hin as [Hin1 | Hin2].
           ++ (* Hin1 : In x (a1 :: l1') *)
              right. apply (proj2 IH2). left. exact Hin1.
           ++ (* Hin2 : In x (a2 :: l2') *)
              simpl in Hin2.
              destruct Hin2 as [Hx | Hin2'].
              ** left. exact Hx.
              ** right. apply (proj2 IH2). right. exact Hin2'.
Qed.


(* Extracted target lemma. *)
Corollary merge_in_right :
  forall x l1 l2,
    In x l2 ->
    In x (merge l1 l2).
Proof.
  intros x l1 l2 H.
  apply (proj2 (merge_in_iff x l1 l2)).
  right. exact H.
Qed.

End CoqLoad_93dff573e290.
