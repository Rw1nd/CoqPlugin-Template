(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: tailcontext_mstk_nonneg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_55b0bd0a63e2.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma tailcontext_mstk_nonneg:
  forall ctx dpc dreg nreg sz,
    (0 <= mstk (tailcontext ctx dpc dreg nreg sz))%Z.
Proof.
  intros. simpl. apply Z.le_max_r.
Qed.

End CoqLoad_55b0bd0a63e2.
