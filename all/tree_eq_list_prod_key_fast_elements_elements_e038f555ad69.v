(* Source: extracted_lemmas-gpt/VFA/VFA_12_SearchTree.v
   Target lemma: searchtree_fast_elements_correct
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e038f555ad69.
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


(* Extracted target lemma. *)
Lemma searchtree_fast_elements_correct :
  forall V (t : tree V),
    fast_elements t = elements t.
Proof.
  intros V t.
  unfold fast_elements.
  rewrite searchtree_fast_elements_tr_correct.
  apply app_nil_r.
Qed.

End CoqLoad_e038f555ad69.
