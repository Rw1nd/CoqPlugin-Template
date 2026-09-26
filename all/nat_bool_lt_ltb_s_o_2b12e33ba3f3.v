(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: reflect_example1'
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2b12e33ba3f3.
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

Lemma if_ltb_bound_6 :
  forall a, (if a <? 5 then a else 2) < 6.
Proof.
  intro a.
  destruct (a <? 5) eqn:H.
  - apply Nat.ltb_lt in H.
    lia.
  - lia.
Qed.


(* Extracted target lemma. *)
Example reflect_example1' :
  forall a, (if a <? 5 then a else 2) < 6.
Proof.
  apply if_ltb_bound_6.
Qed.

End CoqLoad_2b12e33ba3f3.
