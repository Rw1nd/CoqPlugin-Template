(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: tailcontext_dreg
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b40ca41450a9.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma tailcontext_dreg:
  forall ctx dpc0 dreg0 nreg0 sz,
    dreg (tailcontext ctx dpc0 dreg0 nreg0 sz) = dreg0.
Proof.
  reflexivity.
Qed.

End CoqLoad_b40ca41450a9.
