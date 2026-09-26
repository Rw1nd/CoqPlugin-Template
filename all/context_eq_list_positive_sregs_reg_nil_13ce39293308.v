(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sregs_nil
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_13ce39293308.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sregs_nil:
  forall ctx,
    sregs ctx nil = nil.
Proof.
  reflexivity.
Qed.

End CoqLoad_13ce39293308.
