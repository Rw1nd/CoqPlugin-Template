(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: not_In_contents_zero_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4ecf523356e0.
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
Lemma not_In_contents_zero_ms :
  forall l x, ~ In x l -> contents l x = 0.
Proof.
  induction l as [|a l IH]; intros x Hnot.
  - unfold empty. reflexivity.
  - simpl in Hnot.
    simpl.
    unfold union, singleton.
    destruct (x =? a) eqn:Heq.
    + apply Nat.eqb_eq in Heq. subst x.
      exfalso. apply Hnot. left. reflexivity.
    + assert (~ In x l).
      { intro Hin. apply Hnot. right. exact Hin. }
      specialize (IH x H).
      rewrite IH.
      lia.
Qed.

End CoqLoad_4ecf523356e0.
