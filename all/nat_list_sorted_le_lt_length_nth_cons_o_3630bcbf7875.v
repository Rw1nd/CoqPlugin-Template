(* Source: extracted_lemmas-gpt/VFA/VFA_9_Sort.v
   Target lemma: sorted_head_le_nth
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3630bcbf7875.
From VFA Require Import Perm.

Require Import Coq.Arith.Arith.

Require Import Coq.Arith.PeanoNat.

Require Import Coq.Lists.List.

Require Import Coq.Sorting.Permutation.

Require Import Lia.

Import ListNotations.

Inductive sorted : list nat -> Prop :=
  | sorted_nil : sorted []
  | sorted_1 : forall x, sorted [x]
  | sorted_cons :
      forall x y l, x <= y -> sorted (y :: l) -> sorted (x :: y :: l).

Definition is_a_sorting_algorithm (f : list nat -> list nat) :=
  forall al, Permutation al (f al) /\ sorted (f al).

Definition sorted'' (al : list nat) :=
  forall i j, i < j < length al -> nth i al 0 <= nth j al 0.

Definition sorted' (al : list nat) :=
  forall i j iv jv,
    i < j ->
    nth_error al i = Some iv ->
    nth_error al j = Some jv ->
    iv <= jv.

Fixpoint insert (i : nat) (l : list nat) :=
  match l with
  | [] => [i]
  | h :: t => if i <=? h then i :: h :: t else h :: insert i t
  end.

Fixpoint sort (l : list nat) : list nat :=
  match l with
  | [] => []
  | h :: t => insert h (sort t)
  end.

Lemma nth_error_some_lt_proved :
  forall (A : Type) (l : list A) n x,
    nth_error l n = Some x ->
    n < length l.
Proof.
  intros A l n x Hsome.
  (* Use the standard equivalence: nth_error <> None <-> n < length l *)
  apply (proj1 (nth_error_Some (A := A) l n)).
  intro Hnone.
  rewrite Hsome in Hnone.
  discriminate.
Qed.

Lemma nth_error_exists_of_lt :
  forall (A : Type) (l : list A) n,
    n < length l ->
    exists x, nth_error l n = Some x.
Proof.
  induction l as [|a l IH]; intros n Hlt; destruct n; simpl in *.
  - lia.
  - lia.
  - exists a.
    reflexivity.
  - apply IH.
    lia.
Qed.

Lemma nth_error_to_nth :
  forall (A : Type) (l : list A) n x d,
    nth_error l n = Some x ->
    nth n l d = x.
Proof.
  induction l as [|a l IH]; intros n x d H.
  - destruct n; simpl in H; discriminate.
  - destruct n; simpl in *.
    + inversion H; subst; reflexivity.
    + apply IH.
      exact H.
Qed.

Theorem sorted_implies_sorted_prime :
  forall l, sorted l -> sorted' l.
Proof.
  intros l Hsorted.
  unfold sorted'.
  induction Hsorted as [|x|x y l Hxy Hs IH].
  - intros i j iv jv Hij Hi Hj.
    destruct i; simpl in Hi; discriminate.
  - intros i j iv jv Hij Hi Hj.
    destruct i as [|i']; cbn in Hi.
    + inversion Hi; subst iv.
      destruct j as [|j']; cbn in Hj.
      * exfalso; exact (Nat.lt_irrefl 0 Hij).
      * exfalso.
        assert (j' < length ([] : list nat)) as Hlt.
        { eapply nth_error_some_lt_proved; eauto. }
        simpl in Hlt; lia.
    + exfalso.
      (* When i = S i' but al = [x], nth_error can only return Some at i = 0. *)
      assert (S i' < length (x :: [])) as Hlt
        by (eapply nth_error_some_lt_proved; eauto).
      simpl in Hlt; lia.
  - intros i j iv jv Hij Hi Hj.
    destruct i as [|i'].
    + simpl in Hi.
      inversion Hi; subst iv.
      clear Hi.
      destruct j as [|j']; [inversion Hij|].
      destruct j' as [|j''].
      * simpl in Hj.
        inversion Hj; subst jv.
        exact Hxy.
      * apply Nat.le_trans with (m := y).
        -- exact Hxy.
        -- eapply (IH 0 (S j'') y jv).
           ++ lia.
           ++ simpl; reflexivity.
           ++ simpl in Hj; simpl; exact Hj.
    + destruct j as [|j']; [inversion Hij|].
      simpl in Hi, Hj.
      eapply (IH i' j' iv jv).
      * lia.
      * exact Hi.
      * exact Hj.
Qed.

Lemma sorted_head_le_all :
  forall x l n v,
    sorted (x :: l) ->
    nth_error l n = Some v ->
    x <= v.
Proof.
  intros x l n v Hsorted Hnth.
  pose proof (sorted_implies_sorted_prime (x :: l) Hsorted) as Hsorted'.
  unfold sorted' in Hsorted'.
  specialize (Hsorted' 0 (S n) x v).
  apply Hsorted'.
  - lia.
  - reflexivity.
  - simpl.
    exact Hnth.
Qed.


(* Extracted target lemma. *)
Lemma sorted_head_le_nth :
  forall x l n,
    sorted (x :: l) ->
    n < length l ->
    x <= nth n l 0.
Proof.
  intros x l n Hsorted Hlt.
  destruct (nth_error_exists_of_lt nat l n Hlt) as [v Hnth].
  rewrite (nth_error_to_nth nat l n v 0 Hnth).
  apply sorted_head_le_all with (l := l) (n := n) (v := v).
  - exact Hsorted.
  - exact Hnth.
Qed.

End CoqLoad_3630bcbf7875.
