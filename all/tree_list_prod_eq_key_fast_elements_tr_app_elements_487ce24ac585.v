(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_fast_elements_tr_correct
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_487ce24ac585.
From Stdlib Require Import String.

From Stdlib Require Import FunctionalExtensionality.

From VFA Require Import Perm.

From VFA Require Import Maps.

From VFA Require Import Sort.

From VFA Require Import SearchTree.

From Stdlib Require Import List.

From Stdlib Require Import PeanoNat.

From Stdlib Require Import Lia.

Import ListNotations.


(* Extracted target lemma. *)
Lemma searchtree_fast_elements_tr_correct :
  forall V (t : tree V) acc,
    fast_elements_tr t acc = elements t ++ acc.
Proof.
  induction t as [| l IHl k v r IHr]; intros acc; simpl.
  - reflexivity.
  - rewrite IHl, IHr.
    rewrite <- app_assoc.
    reflexivity.
Qed.

End CoqLoad_487ce24ac585.
