(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_splitlong
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fe9e3488c3e1.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_splitlong :
  forall fe hi lo,
    transl_builtin_arg fe (BA_splitlong hi lo) =
    BA_splitlong (transl_builtin_arg fe hi) (transl_builtin_arg fe lo).
Proof.
  reflexivity.
Qed.

End CoqLoad_fe9e3488c3e1.
