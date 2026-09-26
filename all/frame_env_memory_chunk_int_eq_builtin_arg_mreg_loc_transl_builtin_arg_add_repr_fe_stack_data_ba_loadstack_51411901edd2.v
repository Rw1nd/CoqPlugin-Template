(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_loadstack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_51411901edd2.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_loadstack :
  forall fe chunk ofs,
    transl_builtin_arg fe (BA_loadstack chunk ofs) =
    BA_loadstack chunk
      (Ptrofs.add ofs (Ptrofs.repr (fe_stack_data fe))).
Proof.
  reflexivity.
Qed.

End CoqLoad_51411901edd2.
