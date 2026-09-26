(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: spc_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_62589795bf38.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma spc_unfold:
  forall ctx pc,
    spc ctx pc = shiftpos pc (dpc ctx).
Proof.
  reflexivity.
Qed.

End CoqLoad_62589795bf38.
