(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sbuiltinarg_BA
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_db309d113c78.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sbuiltinarg_BA:
  forall ctx r,
    sbuiltinarg ctx (BA r) = BA (sreg ctx r).
Proof.
  reflexivity.
Qed.

End CoqLoad_db309d113c78.
