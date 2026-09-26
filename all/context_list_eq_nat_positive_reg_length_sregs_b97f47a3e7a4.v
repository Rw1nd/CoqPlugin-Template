(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sregs_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b97f47a3e7a4.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sregs_length:
  forall ctx rl,
    length (sregs ctx rl) = length rl.
Proof.
  intros. unfold sregs. rewrite List.map_length. reflexivity.
Qed.

End CoqLoad_b97f47a3e7a4.
