(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: set_instr_value
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_069ceccfe4f3.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma set_instr_value:
  forall pc i s,
    match set_instr pc i s with
    | R x _ _ => x
    end = tt.
Proof.
  reflexivity.
Qed.

End CoqLoad_069ceccfe4f3.
