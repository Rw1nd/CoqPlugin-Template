(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: maybe_swap_correct
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_84c0a155e9f3.
From Stdlib Require Import Strings.String.

From Stdlib Require Export Bool.

From Stdlib Require Export Arith.Arith.

From Stdlib Require Export PeanoNat.

From Stdlib Require Export Arith.EqNat.

From Stdlib Require Export Lia.

From Stdlib Require Export List.

Export ListNotations.

From Stdlib Require Export Permutation.

Definition maybe_swap (al : list nat) : list nat :=
  match al with
  | a :: b :: ar => if b <? a then b :: a :: ar else a :: b :: ar
  | _ => al
  end.

Definition first_le_second (al : list nat) : Prop :=
  match al with
  | a :: b :: _ => a <= b
  | _ => True
  end.

Definition gtb (n m : nat) := m <? n.

Definition geb (n m : nat) := m <=? n.

Definition manual_grade_for_Permutation_properties :
  option (nat * string) := None.

Lemma nat_ltb_true_iff :
  forall n m, (n <? m) = true <-> n < m.
Proof.
  intros n m.
  split; intro H.
  - apply Nat.ltb_lt in H. exact H.
  - apply Nat.ltb_lt. exact H.
Qed.

Lemma nat_ltb_false_iff :
  forall n m, (n <? m) = false <-> n >= m.
Proof.
  intros n m.
  split; intro H.
  - apply Nat.ltb_ge in H. exact H.
  - apply Nat.ltb_ge. exact H.
Qed.

Lemma maybe_swap_perm :
  forall al, Permutation al (maybe_swap al).
Proof.
  intros [|a [|b ar]]; simpl.
  - apply Permutation_refl.
  - apply Permutation_refl.
  - destruct (b <? a) eqn:H.
    + apply perm_swap.
    + apply Permutation_refl.
Qed.

Lemma maybe_swap_first_le_second :
  forall al, first_le_second (maybe_swap al).
Proof.
  intros [|a [|b ar]]; simpl; try exact I.
  destruct (b <? a) eqn:H.
  - pose proof (proj1 (nat_ltb_true_iff b a) H) as Hlt.
    exact (Nat.lt_le_incl _ _ Hlt).
  - pose proof (proj1 (nat_ltb_false_iff b a) H) as Hge.
    exact Hge.
Qed.


(* Extracted target lemma. *)
Theorem maybe_swap_correct :
  forall al,
    Permutation al (maybe_swap al) /\ first_le_second (maybe_swap al).
Proof.
  intro al.
  split.
  - apply maybe_swap_perm.
  - apply maybe_swap_first_le_second.
Qed.

End CoqLoad_84c0a155e9f3.
