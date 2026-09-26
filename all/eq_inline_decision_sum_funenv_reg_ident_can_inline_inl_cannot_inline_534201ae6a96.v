(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: can_inline_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_534201ae6a96.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma can_inline_inl:
  forall fenv r,
    can_inline fenv (inl r) = Cannot_inline fenv (inl r).
Proof.
  reflexivity.
Qed.

End CoqLoad_534201ae6a96.
