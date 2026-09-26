(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_check_reachable_aux_true_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4fda0b0061ab.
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
Lemma linz_check_reachable_aux_true_intro :
  forall reach s pc bb,
    reach !! pc = true ->
    Nodeset.mem pc s = true ->
    check_reachable_aux reach s true pc bb = true.
Proof.
  intros reach s pc bb Hreach Hmem.
  unfold check_reachable_aux.
  rewrite Hreach.
  simpl.
  rewrite Hmem.
  reflexivity.
Qed.

End CoqLoad_4fda0b0061ab.
