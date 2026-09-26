(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_map_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4a8115d82134.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_map_app :
  forall fe args1 args2,
    map (transl_builtin_arg fe) (args1 ++ args2) =
    map (transl_builtin_arg fe) args1 ++
    map (transl_builtin_arg fe) args2.
Proof.
  intros.
  apply map_app.
Qed.

End CoqLoad_4a8115d82134.
