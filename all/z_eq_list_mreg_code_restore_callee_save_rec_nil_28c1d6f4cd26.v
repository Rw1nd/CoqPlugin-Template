(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: restore_callee_save_rec_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28c1d6f4cd26.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma restore_callee_save_rec_nil :
  forall ofs k,
    restore_callee_save_rec [] ofs k = k.
Proof.
  reflexivity.
Qed.

End CoqLoad_28c1d6f4cd26.
