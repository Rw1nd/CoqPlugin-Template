(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_long
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_136626ca4c8f.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_long :
  forall fe n,
    transl_builtin_arg fe (BA_long n) = BA_long n.
Proof.
  reflexivity.
Qed.

End CoqLoad_136626ca4c8f.
