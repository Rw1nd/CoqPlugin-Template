(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: perm_in_iff_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_74ce01367222.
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


(* Extracted target lemma. *)
Lemma perm_in_iff_lemma :
  forall (x : nat) (l1 l2 : list nat),
    Permutation l1 l2 ->
    In x l1 <-> In x l2.
Proof.
  intros z l1 l2 Hperm.
  induction Hperm; simpl.
  - tauto.
  - split; intro H.
    + destruct H as [H | H].
      * left. exact H.
      * right. apply IHHperm. exact H.
    + destruct H as [H | H].
      * left. exact H.
      * right. apply IHHperm. exact H.
  - split; intro H.
    + destruct H as [H | [H | H]].
      * right. left. exact H.
      * left. exact H.
      * right. right. exact H.
    + destruct H as [H | [H | H]].
      * right. left. exact H.
      * left. exact H.
      * right. right. exact H.
  - split; intro H.
    + apply IHHperm2.
      apply IHHperm1.
      exact H.
    + apply IHHperm1.
      apply IHHperm2.
      exact H.
Qed.

End CoqLoad_74ce01367222.
