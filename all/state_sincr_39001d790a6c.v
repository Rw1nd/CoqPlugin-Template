(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sincr_trans_spec
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_39001d790a6c.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sincr_trans_spec:
  forall s1 s2 s3,
    sincr s1 s2 -> sincr s2 s3 -> sincr s1 s3.
Proof.
  intros. eapply sincr_trans; eauto.
Qed.

End CoqLoad_39001d790a6c.
