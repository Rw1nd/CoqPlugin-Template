(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: offset_arg_succ
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ae30547069e9.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma offset_arg_succ :
  forall x,
    offset_arg (x + 1) = offset_arg x + 4.
Proof.
  intros.
  unfold offset_arg.
  lia.
Qed.

End CoqLoad_ae30547069e9.
