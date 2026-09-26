(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_setstack_incoming
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0d796fba0817.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_setstack_incoming :
  forall fe r ofs ty k,
    transl_instr fe (Lsetstack r Incoming ofs ty) k = k.
Proof.
  reflexivity.
Qed.

End CoqLoad_0d796fba0817.
