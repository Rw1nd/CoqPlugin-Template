(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_nodeset_of_list_empty_nodup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a7f22d881b4.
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


(* Extracted target lemma. *)
Lemma linz_nodeset_of_list_empty_nodup :
  forall l s,
    nodeset_of_list l Nodeset.empty = OK s ->
    NoDup l.
Proof.
  intros l s H.
  eapply linz_nodeset_of_list_ok_nodup; eauto.
Qed.

End CoqLoad_9a7f22d881b4.
