(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: initstate_nextnode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0e80f5ceb8fe.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma initstate_nextnode:
  st_nextnode initstate = 1%positive.
Proof.
  reflexivity.
Qed.

End CoqLoad_0e80f5ceb8fe.
