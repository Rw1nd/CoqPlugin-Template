(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: different_length_not_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d948aed2a84.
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

Lemma perm_length_lemma :
  forall (l1 l2 : list nat),
    Permutation l1 l2 ->
    length l1 = length l2.
Proof.
  intros l1 l2 Hperm.
  apply Permutation_length in Hperm.
  exact Hperm.
Qed.


(* Extracted target lemma. *)
Lemma different_length_not_perm :
  forall (l1 l2 : list nat),
    length l1 <> length l2 ->
    ~ Permutation l1 l2.
Proof.
  intros l1 l2 Hneq Hperm.
  apply Hneq.
  apply perm_length_lemma.
  exact Hperm.
Qed.

End CoqLoad_5d948aed2a84.
