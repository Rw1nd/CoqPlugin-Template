(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: transform_program_defs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_589ce18222fb.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).

Lemma transform_program_OK_inv :
  forall p p',
    transform_program p = OK p' ->
    exists used,
      used_globals p (prog_defmap p) = Some used /\
      IS.for_all (global_defined p (prog_defmap p)) used = true /\
      p' =
      {|
        prog_defs := filter_globdefs used nil (List.rev (prog_defs p));
        prog_public := prog_public p;
        prog_main := prog_main p
      |}.
Proof.
  intros p p' H.
  unfold transform_program in H.
  remember (prog_defmap p) as pm eqn:Hpm.
  destruct (used_globals p pm) as [used|] eqn:Hused; try discriminate.
  destruct (IS.for_all (global_defined p pm) used) eqn:Hfa; try discriminate.
  inversion H; subst; clear H.
  exists used.
  split.
  - reflexivity.
  - split.
    + exact Hfa.
    + reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma transform_program_defs :
  forall p p',
    transform_program p = OK p' ->
    exists used,
      used_globals p (prog_defmap p) = Some used /\
      IS.for_all (global_defined p (prog_defmap p)) used = true /\
      prog_defs p' = filter_globdefs used nil (List.rev (prog_defs p)).
Proof.
  intros p p' H.
  destruct (transform_program_OK_inv p p' H)
    as [used [Hused [Hfa Heq]]].
  exists used.
  split.
  - exact Hused.
  - split.
    + exact Hfa.
    + subst p'.
      reflexivity.
Qed.

End CoqLoad_589ce18222fb.
