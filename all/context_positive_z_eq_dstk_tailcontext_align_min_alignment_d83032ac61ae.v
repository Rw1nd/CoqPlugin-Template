(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: tailcontext_dstk
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d83032ac61ae.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma tailcontext_dstk:
  forall ctx dpc dreg nreg sz,
    dstk (tailcontext ctx dpc dreg nreg sz) =
    align (dstk ctx) (min_alignment sz).
Proof.
  reflexivity.
Qed.

End CoqLoad_d83032ac61ae.
