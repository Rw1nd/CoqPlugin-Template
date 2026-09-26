(* Source: extracted_lemmas-gpt/VFA/VFA_4_Perm.v
   Target lemma: maybe_swap_if_gtb_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6721de3f505f.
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
Lemma maybe_swap_if_gtb_false :
  forall a b ar,
    (gtb a b) = false ->
    maybe_swap (a :: b :: ar) = a :: b :: ar.
Proof.
  intros a b ar H.
  simpl.
  unfold gtb in H.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_6721de3f505f.
