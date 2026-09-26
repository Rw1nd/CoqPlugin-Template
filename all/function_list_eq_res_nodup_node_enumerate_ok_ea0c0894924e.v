(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_enumerate_success_nodup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ea0c0894924e.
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

Lemma linz_nodeset_of_list_ok_notin :
  forall l s s' x,
    nodeset_of_list l s = OK s' ->
    In x l ->
    Nodeset.mem x s = false.
Proof.
  induction l as [|a l IH]; simpl; intros s s' x H Hin.
  - contradiction.
  - destruct (Nodeset.mem a s) eqn:Ha; try discriminate.
    destruct Hin as [Hx | Hin].
    + subst.
      exact Ha.
    + specialize (IH (Nodeset.add a s) s' x H Hin).
      destruct (Nodeset.mem x s) eqn:Hxs; auto.
      exfalso.
      pose proof (linz_nodeset_mem_add a x s Hxs) as Hadd.
      rewrite IH in Hadd.
      discriminate.
Qed.

Lemma linz_nodeset_of_list_ok_nodup :
  forall l s s',
    nodeset_of_list l s = OK s' ->
    NoDup l.
Proof.
  induction l as [|a l IH]; simpl; intros s s' H.
  - constructor.
  - destruct (Nodeset.mem a s) eqn:Ha; try discriminate.
    constructor.
    + intro Hin.
      pose proof
        (linz_nodeset_of_list_ok_notin l (Nodeset.add a s) s' a H Hin)
        as Hnot.
      pose proof (linz_nodeset_mem_add_eq a s) as Hadd.
      rewrite Hadd in Hnot.
      discriminate.
    + apply IH with (s := Nodeset.add a s) (s' := s').
      exact H.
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
Lemma linz_enumerate_success_nodup :
  forall f enum,
    enumerate f = OK enum ->
    NoDup enum.
Proof.
  intros f enum H.
  destruct (linz_enumerate_success_inv f enum H) as [s [Hset _]].
  eapply linz_nodeset_of_list_ok_nodup; eauto.
Qed.

End CoqLoad_ea0c0894924e.
