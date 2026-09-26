(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_nodeset_of_list_ok_preserves_acc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_86ff41e44232.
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


(* Extracted target lemma. *)
Lemma linz_nodeset_of_list_ok_preserves_acc :
  forall l s s' x,
    nodeset_of_list l s = OK s' ->
    Nodeset.mem x s = true ->
    Nodeset.mem x s' = true.
Proof.
  intros l s s' x H Hx.
  eapply linz_nodeset_of_list_ok_mem_intro; eauto.
Qed.

End CoqLoad_86ff41e44232.
