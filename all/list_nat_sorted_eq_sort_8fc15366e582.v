(* Source: extracted_lemmas-gpt/VFA/VFA_9_Sort.v
   Target lemma: sort_sorted_id
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8fc15366e582.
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

Lemma insert_le_head :
  forall i h t, i <= h -> insert i (h :: t) = i :: h :: t.
Proof.
  intros i h t Hle.
  simpl.
  apply Nat.leb_le in Hle.
  rewrite Hle.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Theorem sort_sorted_id :
  forall l, sorted l -> sort l = l.
Proof.
  intros l Hsorted.
  induction Hsorted as [|x|x y l Hxy Hs IH].
  - reflexivity.
  - reflexivity.
  - change (insert x (sort (y :: l)) = x :: y :: l).
    rewrite IH.
    apply insert_le_head.
    exact Hxy.
Qed.

End CoqLoad_8fc15366e582.
