(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: perm_app_comm_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac9fdacc4813.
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

Lemma perm_middle_lemma :
  forall (a : nat) l1 l2,
    Permutation (a :: l1 ++ l2) (l1 ++ a :: l2).
Proof.
  intros a l1.
  induction l1 as [|x l1 IH]; intro l2; simpl.
  - apply Permutation_refl.
  - eapply Permutation_trans.
    + apply perm_swap.
    + apply perm_skip.
      apply IH.
Qed.


(* Extracted target lemma. *)
Lemma perm_app_comm_lemma :
  forall l1 l2 : list nat,
    Permutation (l1 ++ l2) (l2 ++ l1).
Proof.
  induction l1 as [|a l1 IH]; intro l2; simpl.
  - rewrite app_nil_r.
    apply Permutation_refl.
  - eapply Permutation_trans.
    + apply perm_skip.
      apply IH.
    + apply perm_middle_lemma.
Qed.

End CoqLoad_ac9fdacc4813.
