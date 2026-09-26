(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: tailcontext_dpc
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_14a9d031cabd.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma tailcontext_dpc:
  forall ctx dpc0 dreg0 nreg0 sz,
    dpc (tailcontext ctx dpc0 dreg0 nreg0 sz) = dpc0.
Proof.
  reflexivity.
Qed.

End CoqLoad_14a9d031cabd.
