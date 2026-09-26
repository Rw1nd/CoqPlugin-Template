(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: perm_cons_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_75a2149377b4.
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
Lemma perm_cons_lemma :
  forall x (l1 l2 : list nat),
    Permutation l1 l2 ->
    Permutation (x :: l1) (x :: l2).
Proof.
  intros x l1 l2 H.
  apply perm_skip.
  exact H.
Qed.

End CoqLoad_75a2149377b4.
