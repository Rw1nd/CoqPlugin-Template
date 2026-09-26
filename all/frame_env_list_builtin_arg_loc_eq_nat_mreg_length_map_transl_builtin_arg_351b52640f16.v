(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_map_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_351b52640f16.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_map_length :
  forall fe args,
    length (map (transl_builtin_arg fe) args) = length args.
Proof.
  intros.
  apply map_length.
Qed.

End CoqLoad_351b52640f16.
