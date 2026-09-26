(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sregs_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_71c610a38d6a.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sregs_app:
  forall ctx rl1 rl2,
    sregs ctx (rl1 ++ rl2) = sregs ctx rl1 ++ sregs ctx rl2.
Proof.
  intros. unfold sregs. rewrite List.map_app. reflexivity.
Qed.

End CoqLoad_71c610a38d6a.
