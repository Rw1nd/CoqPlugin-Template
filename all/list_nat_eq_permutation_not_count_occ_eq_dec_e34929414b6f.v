(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: different_count_occ_not_perm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e34929414b6f.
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

Lemma perm_count_occ_lemma :
  forall (l1 l2 : list nat),
    Permutation l1 l2 ->
    forall x : nat, count_occ Nat.eq_dec l1 x = count_occ Nat.eq_dec l2 x.
Proof.
  intros l1 l2 Hperm.
  induction Hperm; intro a; simpl.
  - reflexivity.
  - destruct (Nat.eq_dec x a); simpl.
    + rewrite IHHperm. reflexivity.
    + rewrite IHHperm. reflexivity.
  - repeat match goal with
           | |- context [Nat.eq_dec ?u ?v] =>
               destruct (Nat.eq_dec u v); subst; simpl; try contradiction
           end; lia.
  - rewrite IHHperm1, IHHperm2.
    reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma different_count_occ_not_perm :
  forall l1 l2 x,
    count_occ Nat.eq_dec l1 x <> count_occ Nat.eq_dec l2 x ->
    ~ Permutation l1 l2.
Proof.
  intros l1 l2 x Hneq Hperm.
  apply Hneq.
  apply perm_count_occ_lemma.
  exact Hperm.
Qed.

End CoqLoad_e34929414b6f.
