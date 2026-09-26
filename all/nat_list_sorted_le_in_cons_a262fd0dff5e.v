(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: sorted_cons_intro_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a262fd0dff5e.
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
Lemma sorted_cons_intro_ms :
  forall x l,
    sorted l ->
    (forall y, In y l -> x <= y) ->
    sorted (x :: l).
Proof.
  intros x l Hs Hle.
  destruct l as [|a l'].
  - constructor.
  - apply sorted_cons.
    + apply Hle. left. reflexivity.
    + exact Hs.
Qed.

End CoqLoad_a262fd0dff5e.
