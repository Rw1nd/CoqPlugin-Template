(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: maybe_swap_perm_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_23a94ccf5103.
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


(* Extracted target lemma. *)
Lemma maybe_swap_perm_sym :
  forall al, Permutation (maybe_swap al) al.
Proof.
  intro al.
  apply Permutation_sym.
  apply maybe_swap_perm.
Qed.

End CoqLoad_23a94ccf5103.
