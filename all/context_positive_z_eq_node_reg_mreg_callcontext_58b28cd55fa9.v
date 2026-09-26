(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: callcontext_mreg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_58b28cd55fa9.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma callcontext_mreg:
  forall ctx dpc dreg nreg sz retpc retreg,
    mreg (callcontext ctx dpc dreg nreg sz retpc retreg) = nreg.
Proof.
  reflexivity.
Qed.

End CoqLoad_58b28cd55fa9.
