(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_loc_parameters_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a934380924e.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_loc_parameters_length :
  forall s, length (loc_parameters s) = length (loc_arguments s).
Proof.
  intro s.
  unfold loc_parameters.
  rewrite map_length.
  reflexivity.
Qed.

End CoqLoad_8a934380924e.
