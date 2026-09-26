(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: callcontext_mstk
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6a3d1a03e7c7.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma callcontext_mstk:
  forall ctx dpc dreg nreg sz retpc retreg,
    mstk (callcontext ctx dpc dreg nreg sz retpc retreg) = Z.max sz 0.
Proof.
  reflexivity.
Qed.

End CoqLoad_6a3d1a03e7c7.
