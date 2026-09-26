(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_stack_nonlocal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6b405e904701.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_stack_nonlocal :
  forall fe sl ofs ty,
    sl <> Local ->
    transl_builtin_arg fe (BA (S sl ofs ty)) = BA_int Int.zero.
Proof.
  intros fe sl ofs ty Hsl.
  destruct sl; simpl; try reflexivity; contradiction.
Qed.

End CoqLoad_6b405e904701.
