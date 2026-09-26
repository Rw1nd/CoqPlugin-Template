(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Lop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cce220c653b9.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_Lop :
  forall fe op args res k,
    transl_instr fe (Lop op args res) k =
    Mop (transl_op fe op) args res :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_cce220c653b9.
