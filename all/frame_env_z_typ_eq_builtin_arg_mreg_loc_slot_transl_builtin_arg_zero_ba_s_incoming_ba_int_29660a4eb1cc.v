(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_stack_incoming
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_29660a4eb1cc.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_stack_incoming :
  forall fe ofs ty,
    transl_builtin_arg fe (BA (S Incoming ofs ty)) = BA_int Int.zero.
Proof.
  reflexivity.
Qed.

End CoqLoad_29660a4eb1cc.
