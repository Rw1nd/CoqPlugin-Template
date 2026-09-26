(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_builtin_arg_loadglobal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce77f8d83009.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_builtin_arg_loadglobal :
  forall fe chunk id ofs,
    transl_builtin_arg fe (BA_loadglobal chunk id ofs) =
    BA_loadglobal chunk id ofs.
Proof.
  reflexivity.
Qed.

End CoqLoad_ce77f8d83009.
