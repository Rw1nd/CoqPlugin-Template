(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_globdef_lookup_same_external
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6109337a452e.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_globdef_lookup_same_external:
  forall io fenv id ef,
    PTree.get id (add_globdef io fenv (id, Gfun (External ef))) = None.
Proof.
  intros. unfold add_globdef. apply PTree.grs.
Qed.

End CoqLoad_6109337a452e.
