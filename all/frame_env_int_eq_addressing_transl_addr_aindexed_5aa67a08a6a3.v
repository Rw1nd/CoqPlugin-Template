(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_addr_Aindexed
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5aa67a08a6a3.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_addr_Aindexed :
  forall fe n,
    transl_addr fe (Aindexed n) = Aindexed n.
Proof.
  reflexivity.
Qed.

End CoqLoad_5aa67a08a6a3.
