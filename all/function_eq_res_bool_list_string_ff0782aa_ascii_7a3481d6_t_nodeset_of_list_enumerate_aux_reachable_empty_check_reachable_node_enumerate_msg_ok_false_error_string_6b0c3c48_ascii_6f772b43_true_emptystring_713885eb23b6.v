(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_enumerate_error_wrong_enumeration
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_713885eb23b6.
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


(* Extracted target lemma. *)
Lemma linz_enumerate_error_wrong_enumeration :
  forall f s,
    nodeset_of_list (enumerate_aux f (reachable f)) Nodeset.empty = OK s ->
    check_reachable f (reachable f) s = false ->
    enumerate f = Error (msg ("Linearize: wrong enumeration"%string)).
Proof.
  intros f s Hset Hcheck.
  unfold enumerate.
  simpl.
  rewrite Hset.
  simpl.
  rewrite Hcheck.
  reflexivity.
Qed.

End CoqLoad_713885eb23b6.
