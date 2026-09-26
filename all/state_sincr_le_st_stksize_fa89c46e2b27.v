(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sincr_stksize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fa89c46e2b27.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sincr_stksize:
  forall s1 s2,
    sincr s1 s2 -> (st_stksize s1 <= st_stksize s2)%Z.
Proof.
  intros s1 s2 H. destruct H. assumption.
Qed.

End CoqLoad_fa89c46e2b27.
