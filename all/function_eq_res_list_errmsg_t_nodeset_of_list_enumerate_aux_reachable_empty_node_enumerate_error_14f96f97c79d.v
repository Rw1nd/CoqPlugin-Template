(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_enumerate_error_duplicates
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_14f96f97c79d.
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
Lemma linz_enumerate_error_duplicates :
  forall f m,
    nodeset_of_list (enumerate_aux f (reachable f)) Nodeset.empty = Error m ->
    enumerate f = Error m.
Proof.
  intros f m H.
  unfold enumerate.
  simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_14f96f97c79d.
