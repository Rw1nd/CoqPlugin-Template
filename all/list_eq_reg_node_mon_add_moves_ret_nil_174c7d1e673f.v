(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_moves_nil_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_174c7d1e673f.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_moves_nil_right:
  forall srcs succ,
    add_moves srcs nil succ = ret succ.
Proof.
  destruct srcs; reflexivity.
Qed.

End CoqLoad_174c7d1e673f.
