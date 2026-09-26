(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sincr_nextnode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_096f78618a00.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sincr_nextnode:
  forall s1 s2,
    sincr s1 s2 -> Ple (st_nextnode s1) (st_nextnode s2).
Proof.
  intros s1 s2 H. destruct H. assumption.
Qed.

End CoqLoad_096f78618a00.
