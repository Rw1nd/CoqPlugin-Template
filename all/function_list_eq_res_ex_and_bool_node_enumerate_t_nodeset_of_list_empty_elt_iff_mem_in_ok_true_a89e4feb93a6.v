(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_enumerate_success_mem_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a89e4feb93a6.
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

Lemma linz_nodeset_mem_add_eq :
  forall x s,
    Nodeset.mem x (Nodeset.add x s) = true.
Proof.
  intros x s.
  apply Nodeset.mem_1.
  apply Nodeset.add_1.
  reflexivity.
Qed.

Lemma linz_nodeset_mem_add :
  forall x y s,
    Nodeset.mem y s = true ->
    Nodeset.mem y (Nodeset.add x s) = true.
Proof.
  intros x y s H.
  apply Nodeset.mem_1.
  apply Nodeset.add_2.
  apply Nodeset.mem_2.
  exact H.
Qed.

Lemma linz_nodeset_mem_add_inv :
  forall x y s,
    Nodeset.mem y (Nodeset.add x s) = true ->
    y = x \/ Nodeset.mem y s = true.
Proof.
  intros x y s H.
  destruct (peq y x) as [Heq | Hneq].
  - left; exact Heq.
  - right.
    apply Nodeset.mem_1.
    eapply Nodeset.add_3.
    + intro Heq.
      apply Hneq.
      symmetry.
      exact Heq.
    + apply Nodeset.mem_2.
      exact H.
Qed.

Lemma linz_nodeset_mem_empty :
  forall x,
    Nodeset.mem x Nodeset.empty = false.
Proof.
  intros x.
  destruct (Nodeset.mem x Nodeset.empty) eqn:Hm.
  - exfalso.
    pose proof Nodeset.empty_1 as Hempty.
    specialize (Hempty x).
    apply Hempty.
    apply Nodeset.mem_2.
    exact Hm.
  - reflexivity.
Qed.

Lemma linz_nodeset_of_list_ok_mem_intro :
  forall l s s' x,
    nodeset_of_list l s = OK s' ->
    (Nodeset.mem x s = true \/ In x l) ->
    Nodeset.mem x s' = true.
Proof.
  induction l as [|a l IH]; simpl; intros s s' x H Hx.
  - inversion H; subst.
    destruct Hx as [Hx | Hx].
    + exact Hx.
    + contradiction.
  - destruct (Nodeset.mem a s) eqn:Ha; try discriminate.
    apply IH with (x := x) in H.
    + exact H.
    + destruct Hx as [Hs | HIn].
      * left.
        apply linz_nodeset_mem_add.
        exact Hs.
      * destruct HIn as [Hx | Hin].
        -- subst.
           left.
           apply linz_nodeset_mem_add_eq.
        -- right.
           exact Hin.
Qed.

Lemma linz_nodeset_of_list_ok_mem_elim :
  forall l s s' x,
    nodeset_of_list l s = OK s' ->
    Nodeset.mem x s' = true ->
    Nodeset.mem x s = true \/ In x l.
Proof.
  induction l as [|a l IH]; simpl; intros s s' x H Hmem.
  - inversion H; subst.
    left.
    exact Hmem.
  - destruct (Nodeset.mem a s) eqn:Ha; try discriminate.
    specialize (IH (Nodeset.add a s) s' x H Hmem).
    destruct IH as [Hacc | Hin].
    + apply linz_nodeset_mem_add_inv in Hacc.
      destruct Hacc as [Heq | Hs].
      * subst.
        right.
        left.
        reflexivity.
      * left.
        exact Hs.
    + right.
      right.
      exact Hin.
Qed.

Lemma linz_nodeset_of_list_empty_mem_iff :
  forall l s x,
    nodeset_of_list l Nodeset.empty = OK s ->
    (Nodeset.mem x s = true <-> In x l).
Proof.
  intros l s x H.
  split.
  - intro Hmem.
    pose proof
      (linz_nodeset_of_list_ok_mem_elim l Nodeset.empty s x H Hmem)
      as Hinv.
    destruct Hinv as [Hempty | Hin].
    + rewrite linz_nodeset_mem_empty in Hempty.
      discriminate.
    + exact Hin.
  - intro Hin.
    eapply linz_nodeset_of_list_ok_mem_intro; eauto.
Qed.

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
Lemma linz_enumerate_success_mem_iff :
  forall f enum,
    enumerate f = OK enum ->
    exists s,
      nodeset_of_list enum Nodeset.empty = OK s /\
      forall x, Nodeset.mem x s = true <-> In x enum.
Proof.
  intros f enum H.
  destruct (linz_enumerate_success_inv f enum H) as [s [Hset _]].
  exists s.
  split.
  - exact Hset.
  - intro x.
    eapply linz_nodeset_of_list_empty_mem_iff; eauto.
Qed.

End CoqLoad_a89e4feb93a6.
