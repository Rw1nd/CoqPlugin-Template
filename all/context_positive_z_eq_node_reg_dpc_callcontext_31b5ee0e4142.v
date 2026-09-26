(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: callcontext_dpc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_31b5ee0e4142.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma callcontext_dpc:
  forall ctx dpc0 dreg0 nreg0 sz retpc retreg,
    dpc (callcontext ctx dpc0 dreg0 nreg0 sz retpc retreg) = dpc0.
Proof.
  reflexivity.
Qed.

End CoqLoad_31b5ee0e4142.
