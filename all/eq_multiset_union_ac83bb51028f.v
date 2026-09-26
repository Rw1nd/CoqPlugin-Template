(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: union_cancel_l_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ac83bb51028f.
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
Lemma union_cancel_l_ms :
  forall a b c : multiset, union a b = union a c -> b = c.
Proof.
  intros a b c H.
  extensionality x.
  pose proof (f_equal (fun m => m x) H) as Hx.
  unfold union in Hx.
  lia.
Qed.

End CoqLoad_ac83bb51028f.
