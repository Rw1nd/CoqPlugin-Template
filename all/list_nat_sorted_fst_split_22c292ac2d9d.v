(* Source: extracted_lemmas-gpt/VFA/VFA_13_Merge.v
   Target lemma: split_sorted_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_22c292ac2d9d.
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

Lemma split_Forall_fst :
  forall (X : Type) (P : X -> Prop) (l : list X),
    Forall P l ->
    Forall P (fst (split l)).
Proof.
  intros X P.
  apply (list_ind2 X
           (fun l => Forall P l -> Forall P (fst (split l)))).
  - intros Hfor. simpl. constructor.
  - intros a Hfor. simpl. exact Hfor.
  - intros a b l IH Hfor.
    inversion Hfor as [|? ? Ha Hrest]; subst.
    inversion Hrest as [|? ? Hb Htl]; subst.
    simpl.
    destruct (split l) as [l1 l2] eqn:Es. simpl.
    constructor.
    + exact Ha.
    + specialize (IH Htl).
      exact IH.
Qed.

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

Lemma sorted_tail_inv :
  forall x l,
    sorted (x :: l) ->
    sorted l.
Proof.
  intros x l Hsorted.
  destruct l as [|y l'].
  - constructor.
  - inversion Hsorted; subst. assumption.
Qed.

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

Lemma sorted_cons_intro :
  forall x l,
    sorted l ->
    Forall (fun y => x <= y) l ->
    sorted (x :: l).
Proof.
  intros x l Hsorted Hall.
  destruct l as [|y l'].
  - constructor.
  - inversion Hall as [|? ? Hxy Hall']; subst.
    constructor; assumption.
Qed.


(* Extracted target lemma. *)
Lemma split_sorted_fst :
  forall l,
    sorted l ->
    sorted (fst (split l)).
Proof.
  apply (list_ind2 nat
           (fun l => sorted l -> sorted (fst (split l)))).
  - intros Hs. simpl. exact Hs.
  - intros a Hs. simpl. exact Hs.
  - intros a b l IH Hs.
    pose proof (sorted_tail_inv a (b :: l) Hs) as Hbl.
    pose proof (sorted_tail_inv b l Hbl) as Hl.
    pose proof (sorted_all_tail (a :: b :: l) Hs) as Hall.
    inversion Hall as [|? ? Hab Hall_l]; subst.
    destruct (split l) as [l1 l2] eqn:Es. simpl.
    rewrite Es. simpl.
    apply sorted_cons_intro.
    + specialize (IH Hl).
      exact IH.
    + pose proof (split_Forall_fst nat (fun y => a <= y) l Hall_l) as Hf.
      rewrite Es in Hf. simpl in Hf.
      exact Hf.
Qed.

End CoqLoad_22c292ac2d9d.
