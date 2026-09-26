(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: callcontext_retinfo
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f20d8b2f77f.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma callcontext_retinfo:
  forall ctx dpc dreg nreg sz retpc retreg,
    retinfo (callcontext ctx dpc dreg nreg sz retpc retreg) =
    Some (spc ctx retpc, sreg ctx retreg).
Proof.
  reflexivity.
Qed.

End CoqLoad_3f20d8b2f77f.
