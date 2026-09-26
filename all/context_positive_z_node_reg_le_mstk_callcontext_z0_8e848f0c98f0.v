(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: callcontext_mstk_nonneg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8e848f0c98f0.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma callcontext_mstk_nonneg:
  forall ctx dpc dreg nreg sz retpc retreg,
    (0 <= mstk (callcontext ctx dpc dreg nreg sz retpc retreg))%Z.
Proof.
  intros. simpl. apply Z.le_max_r.
Qed.

End CoqLoad_8e848f0c98f0.
