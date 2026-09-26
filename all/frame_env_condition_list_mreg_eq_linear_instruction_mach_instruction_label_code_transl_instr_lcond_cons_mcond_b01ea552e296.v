(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_instr_Lcond
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b01ea552e296.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_instr_Lcond :
  forall fe cond args lbl k,
    transl_instr fe (Lcond cond args lbl) k =
    Mcond cond args lbl :: k.
Proof.
  reflexivity.
Qed.

End CoqLoad_b01ea552e296.
