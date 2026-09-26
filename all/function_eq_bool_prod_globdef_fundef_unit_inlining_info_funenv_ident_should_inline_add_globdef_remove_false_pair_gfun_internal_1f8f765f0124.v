(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_globdef_internal_noinline
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1f8f765f0124.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_globdef_internal_noinline:
  forall io fenv id f,
    should_inline io id f = false ->
    add_globdef io fenv (id, Gfun (Internal f)) = PTree.remove id fenv.
Proof.
  intros. unfold add_globdef. rewrite H. reflexivity.
Qed.

End CoqLoad_1f8f765f0124.
