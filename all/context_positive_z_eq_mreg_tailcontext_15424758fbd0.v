(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: tailcontext_mreg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_15424758fbd0.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma tailcontext_mreg:
  forall ctx dpc dreg nreg sz,
    mreg (tailcontext ctx dpc dreg nreg sz) = nreg.
Proof.
  reflexivity.
Qed.

End CoqLoad_15424758fbd0.
