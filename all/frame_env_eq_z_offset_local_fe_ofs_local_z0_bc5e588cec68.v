(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: offset_local_0
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bc5e588cec68.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma offset_local_0 :
  forall fe,
    offset_local fe 0 = fe_ofs_local fe.
Proof.
  intros.
  unfold offset_local.
  lia.
Qed.

End CoqLoad_bc5e588cec68.
