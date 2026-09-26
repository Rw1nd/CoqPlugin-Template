(* Source: extracted_lemmas-gpt/VFA/VFA_10_Multiset.v
   Target lemma: sorted_app_ms
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f09eb2e04742.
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

Lemma sorted_tail_ms :
  forall x l, sorted (x :: l) -> sorted l.
Proof.
  intros x l Hs.
  destruct l as [|y l'].
  - constructor.
  - apply (proj2 (sorted_inv_ms x y l' Hs)).
Qed.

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


(* Extracted target lemma. *)
Lemma sorted_app_ms :
  forall l1 l2,
    sorted l1 ->
    sorted l2 ->
    (forall x y, In x l1 -> In y l2 -> x <= y) ->
    sorted (l1 ++ l2).
Proof.
  induction l1 as [|a l1 IH]; intros l2 Hs1 Hs2 Hbound.
  - simpl. exact Hs2.
  - simpl.
    apply sorted_cons_intro_ms.
    + apply IH.
      * apply sorted_tail_ms with (x := a). exact Hs1.
      * exact Hs2.
      * intros x y Hinx Hiny.
        apply Hbound; [simpl; right; exact Hinx | exact Hiny].
    + intros y Hin.
      apply in_app_or in Hin.
      destruct Hin as [Hin | Hin].
      * eapply sorted_head_le_all_ms; eauto.
      * apply Hbound; [left; reflexivity | exact Hin].
Qed.

End CoqLoad_f09eb2e04742.
