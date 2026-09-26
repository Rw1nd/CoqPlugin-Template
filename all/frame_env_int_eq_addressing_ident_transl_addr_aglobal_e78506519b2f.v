(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transl_addr_Aglobal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e78506519b2f.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transl_addr_Aglobal :
  forall fe id ofs,
    transl_addr fe (Aglobal id ofs) = Aglobal id ofs.
Proof.
  reflexivity.
Qed.

End CoqLoad_e78506519b2f.
