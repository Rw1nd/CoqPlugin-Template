(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: sorted_head_le_all_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_19f5ad53f8d1.
From Stdlib Require Import Strings.String.

From Stdlib Require Import FunctionalExtensionality.

From VFA Require Import Perm.

From VFA Require Import Sort.

From Stdlib Require Import Lists.List.

From Stdlib Require Import Arith.Arith.

From Stdlib Require Import Arith.PeanoNat.

From Stdlib Require Import Lia.

From Stdlib Require Import Sorting.Permutation.

Import ListNotations.

Definition value := nat.

Definition multiset := value -> nat.

Definition union (a b : multiset) : multiset := fun x => a x + b x.

Definition empty : multiset := fun x => 0.

Definition singleton (v : value) : multiset :=
  fun x => if x =? v then 1 else 0.

Fixpoint contents (al : list value) : multiset :=
  match al with
  | [] => empty
  | a :: bl => union (singleton a) (contents bl)
  end.

Definition is_a_sorting_algorithm' (f : list nat -> list nat) :=
  forall al, contents al = contents (f al) /\ sorted (f al).

Lemma sorted_inv_ms :
  forall x y l, sorted (x :: y :: l) -> x <= y /\ sorted (y :: l).
Proof.
  intros x y l Hs.
  inversion Hs; subst.
  split; assumption.
Qed.


(* Extracted target lemma. *)
Lemma sorted_head_le_all_ms :
  forall x l y, sorted (x :: l) -> In y l -> x <= y.
Proof.
  intros x l.
  revert x.
  induction l as [|a l IH]; intros x y Hs Hin.
  - contradiction.
  - simpl in Hin.
    destruct Hin as [Hin | Hin].
    + subst y.
      destruct (sorted_inv_ms x a l Hs) as [Hxa _].
      exact Hxa.
    + destruct (sorted_inv_ms x a l Hs) as [Hxa Hsorted].
      assert (a <= y).
      { apply IH with (x := a); assumption. }
      lia.
Qed.

End CoqLoad_19f5ad53f8d1.
