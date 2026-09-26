(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: sros_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ec20ccc86993.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma sros_inl:
  forall ctx r,
    sros ctx (inl r) = inl (sreg ctx r).
Proof.
  reflexivity.
Qed.

End CoqLoad_ec20ccc86993.
