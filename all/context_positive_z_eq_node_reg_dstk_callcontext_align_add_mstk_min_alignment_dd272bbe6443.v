(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: callcontext_dstk
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_dd272bbe6443.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma callcontext_dstk:
  forall ctx dpc dreg nreg sz retpc retreg,
    dstk (callcontext ctx dpc dreg nreg sz retpc retreg) =
    align (dstk ctx + mstk ctx) (min_alignment sz).
Proof.
  reflexivity.
Qed.

End CoqLoad_dd272bbe6443.
