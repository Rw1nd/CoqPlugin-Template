(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: tailcontext_retinfo
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5cca1c1a6bbe.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma tailcontext_retinfo:
  forall ctx dpc dreg nreg sz,
    retinfo (tailcontext ctx dpc dreg nreg sz) = retinfo ctx.
Proof.
  reflexivity.
Qed.

End CoqLoad_5cca1c1a6bbe.
