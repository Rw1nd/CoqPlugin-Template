(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_code_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_57ff8348f257.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_code_nil :
  forall fe,
    transl_code fe nil = nil.
Proof.
  intros.
  unfold transl_code.
  reflexivity.
Qed.

End CoqLoad_57ff8348f257.
