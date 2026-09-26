(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_globdef_lookup_same_inline
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06ce48671043.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_globdef_lookup_same_inline:
  forall io fenv id f,
    should_inline io id f = true ->
    PTree.get id (add_globdef io fenv (id, Gfun (Internal f))) = Some f.
Proof.
  intros. unfold add_globdef. rewrite H. apply PTree.gss.
Qed.

End CoqLoad_06ce48671043.
