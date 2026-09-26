(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: callcontext_dreg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e2e85b66121d.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma callcontext_dreg:
  forall ctx dpc0 dreg0 nreg0 sz retpc retreg,
    dreg (callcontext ctx dpc0 dreg0 nreg0 sz retpc retreg) = dreg0.
Proof.
  reflexivity.
Qed.

End CoqLoad_e2e85b66121d.
