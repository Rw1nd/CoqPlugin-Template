(* Source: extracted_lemmas-gpt/VFA/VFA_9_Sort.v
   Target lemma: sort_permutes_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_470ab10024da.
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

Theorem insert_permutes :
  forall i l, Permutation (i :: l) (insert i l).
Proof.
  intros i l.
  induction l as [|a l IH]; simpl.
  - apply Permutation_refl.
  - destruct (i <=? a) eqn:Hcmp.
    + apply Permutation_refl.
    + eapply Permutation_trans.
      * apply perm_swap.
      * apply perm_skip.
        apply IH.
Qed.

Theorem sort_permutes :
  forall l, Permutation l (sort l).
Proof.
  induction l as [|a l IH]; simpl.
  - apply Permutation_refl.
  - eapply Permutation_trans.
    + apply perm_skip.
      exact IH.
    + apply insert_permutes.
Qed.


(* Extracted target lemma. *)
Corollary sort_permutes_sym :
  forall l, Permutation (sort l) l.
Proof.
  intro l.
  apply Permutation_sym.
  apply sort_permutes.
Qed.

End CoqLoad_470ab10024da.
