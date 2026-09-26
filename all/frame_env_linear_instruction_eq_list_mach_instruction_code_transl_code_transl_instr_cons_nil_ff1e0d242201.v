(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_code_singleton
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ff1e0d242201.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_code_singleton :
  forall fe i,
    transl_code fe [i] = transl_instr fe i nil.
Proof.
  intros.
  unfold transl_code.
  simpl.
  reflexivity.
Qed.

End CoqLoad_ff1e0d242201.
