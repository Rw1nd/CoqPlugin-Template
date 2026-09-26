(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_stack_cases
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f44801c75a22.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_stack_cases :
  forall fe sl ofs ty,
    transl_builtin_arg fe (BA (S sl ofs ty)) =
    match sl with
    | Local =>
        BA_loadstack (chunk_of_type ty) (Ptrofs.repr (offset_local fe ofs))
    | Incoming => BA_int Int.zero
    | Outgoing => BA_int Int.zero
    end.
Proof.
  intros.
  destruct sl; reflexivity.
Qed.

End CoqLoad_f44801c75a22.
