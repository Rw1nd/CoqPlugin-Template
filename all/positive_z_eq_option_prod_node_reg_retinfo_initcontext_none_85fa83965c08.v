(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: initcontext_retinfo
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_85fa83965c08.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma initcontext_retinfo:
  forall dpc dreg nreg sz,
    retinfo (initcontext dpc dreg nreg sz) = None.
Proof.
  reflexivity.
Qed.

End CoqLoad_85fa83965c08.
