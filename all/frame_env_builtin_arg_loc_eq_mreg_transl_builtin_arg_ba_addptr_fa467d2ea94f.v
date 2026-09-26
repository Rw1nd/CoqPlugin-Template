(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_addptr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa467d2ea94f.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_addptr :
  forall fe a1 a2,
    transl_builtin_arg fe (BA_addptr a1 a2) =
    BA_addptr (transl_builtin_arg fe a1) (transl_builtin_arg fe a2).
Proof.
  reflexivity.
Qed.

End CoqLoad_fa467d2ea94f.
