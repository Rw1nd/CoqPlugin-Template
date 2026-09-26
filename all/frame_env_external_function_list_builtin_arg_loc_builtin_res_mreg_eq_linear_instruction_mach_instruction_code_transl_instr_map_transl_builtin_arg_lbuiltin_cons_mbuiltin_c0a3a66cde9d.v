(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Lbuiltin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c0a3a66cde9d.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_Lbuiltin :
  forall fe ef args dst k,
    transl_instr fe (Lbuiltin ef args dst) k =
    Mbuiltin ef (map (transl_builtin_arg fe) args) dst :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_c0a3a66cde9d.
