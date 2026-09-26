(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_enumerate_success_check
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_838fc07a62d0.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Maps Ordered Errors Lattice Kildall.

From compcert Require Import AST Op Locations LTL Linear.

From compcert Require Import Linearize.

From Coq Require Import List String.

Import Linearize.

Import ListNotations.

Definition linz_linear_is_label (i : Linear.instruction) : bool :=
  match i with
  | Linear.Llabel _ => true
  | _ => false
  end.

Lemma linz_enumerate_success_inv :
  forall f enum,
    enumerate f = OK enum ->
    exists s,
      nodeset_of_list enum Nodeset.empty = OK s /\
      check_reachable f (reachable f) s = true.
Proof.
  intros f enum H.
  unfold enumerate in H.
  simpl in H.
  remember (nodeset_of_list (enumerate_aux f (reachable f)) Nodeset.empty) as r eqn:Hr.
  destruct r as [s | m]; simpl in H; try discriminate.
  destruct (check_reachable f (reachable f) s) eqn:Hcheck; inversion H; subst.
  exists s.
  split.
  - symmetry.
    exact Hr.
  - exact Hcheck.
Qed.


(* Extracted target lemma. *)
Lemma linz_enumerate_success_check :
  forall f enum s,
    enumerate f = OK enum ->
    nodeset_of_list enum Nodeset.empty = OK s ->
    check_reachable f (reachable f) s = true.
Proof.
  intros f enum s Hen Hset.
  destruct (linz_enumerate_success_inv f enum Hen) as [s' [Hset' Hcheck]].
  rewrite Hset' in Hset.
  inversion Hset; subst.
  exact Hcheck.
Qed.

End CoqLoad_838fc07a62d0.
