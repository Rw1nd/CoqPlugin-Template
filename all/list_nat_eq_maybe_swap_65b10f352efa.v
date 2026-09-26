(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: maybe_swap_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_65b10f352efa.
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

Lemma nat_ltb_false_iff :
  forall n m, (n <? m) = false <-> n >= m.
Proof.
  intros n m.
  split; intro H.
  - apply Nat.ltb_ge in H. exact H.
  - apply Nat.ltb_ge. exact H.
Qed.


(* Extracted target lemma. *)
Lemma maybe_swap_idempotent :
  forall al, maybe_swap (maybe_swap al) = maybe_swap al.
Proof.
  intros [|a [|b ar]]; simpl; try reflexivity.
  destruct (b <? a) eqn:H.
  - apply Nat.ltb_lt in H.
    simpl.
    assert ((a <? b) = false) as Hab.
    {
      apply nat_ltb_false_iff.
      lia.
    }
    rewrite Hab.
    reflexivity.
  - simpl.
    rewrite H.
    reflexivity.
Qed.

End CoqLoad_65b10f352efa.
