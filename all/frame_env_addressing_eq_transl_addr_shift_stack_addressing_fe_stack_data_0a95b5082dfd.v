(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_addr_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0a95b5082dfd.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_addr_eq :
  forall fe addr,
    transl_addr fe addr = shift_stack_addressing (fe_stack_data fe) addr.
Proof.
  reflexivity.
Qed.

End CoqLoad_0a95b5082dfd.
