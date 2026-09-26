(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: perm_app_head_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_84f461d5e62a.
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
Lemma perm_app_head_lemma :
  forall (l1 l2 p : list nat),
    Permutation l1 l2 ->
    Permutation (p ++ l1) (p ++ l2).
Proof.
  intros l1 l2 p Hperm.
  induction p as [|x p IHp]; simpl.
  - exact Hperm.
  - apply perm_skip.
    exact IHp.
Qed.

End CoqLoad_84f461d5e62a.
