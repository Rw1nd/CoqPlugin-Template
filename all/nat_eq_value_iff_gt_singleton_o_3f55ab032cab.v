(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: singleton_gt0_iff_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f55ab032cab.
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


(* Extracted target lemma. *)
Lemma singleton_gt0_iff_ms :
  forall v x, singleton v x > 0 <-> x = v.
Proof.
  intros v x.
  unfold singleton.
  destruct (x =? v) eqn:Heq.
  - apply Nat.eqb_eq in Heq.
    split; intro H.
    + exact Heq.
    + subst x. lia.
  - apply Nat.eqb_neq in Heq.
    split; intro H.
    + lia.
    + contradiction.
Qed.

End CoqLoad_3f55ab032cab.
