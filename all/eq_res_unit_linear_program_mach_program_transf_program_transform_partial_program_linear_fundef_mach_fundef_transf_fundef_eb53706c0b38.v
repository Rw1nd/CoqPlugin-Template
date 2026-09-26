(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transf_program_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eb53706c0b38.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transf_program_eq :
  forall p,
    transf_program p = transform_partial_program transf_fundef p.
Proof.
  reflexivity.
Qed.

End CoqLoad_eb53706c0b38.
