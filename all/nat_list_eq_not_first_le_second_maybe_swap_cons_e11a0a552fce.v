(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: maybe_swap_when_not_first_le_second
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e11a0a552fce.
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

Lemma nat_gtb_true_iff :
  forall n m, (gtb n m) = true <-> n > m.
Proof.
  intros n m.
  split; intro H.
  - unfold gtb in H.
    apply Nat.ltb_lt in H.
    lia.
  - unfold gtb.
    apply Nat.ltb_lt.
    lia.
Qed.

Lemma maybe_swap_if_gtb_true :
  forall a b ar,
    (gtb a b) = true ->
    maybe_swap (a :: b :: ar) = b :: a :: ar.
Proof.
  intros a b ar H.
  simpl.
  unfold gtb in H.
  rewrite H.
  reflexivity.
Qed.

Lemma maybe_swap_swapped :
  forall a b ar,
    a > b ->
    maybe_swap (a :: b :: ar) = b :: a :: ar.
Proof.
  intros a b ar Hab.
  apply maybe_swap_if_gtb_true.
  apply nat_gtb_true_iff.
  exact Hab.
Qed.


(* Extracted target lemma. *)
Lemma maybe_swap_when_not_first_le_second :
  forall a b ar,
    ~ first_le_second (a :: b :: ar) ->
    maybe_swap (a :: b :: ar) = b :: a :: ar.
Proof.
  intros a b ar H.
  apply maybe_swap_swapped.
  simpl in H.
  lia.
Qed.

End CoqLoad_e11a0a552fce.
