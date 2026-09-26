(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: add_globdef_lookup_same_var
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_885c5d6a0bad.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma add_globdef_lookup_same_var:
  forall io fenv id (gv: globvar unit),
    PTree.get id (add_globdef io fenv (id, Gvar gv)) = None.
Proof.
  intros. unfold add_globdef. apply PTree.grs.
Qed.

End CoqLoad_885c5d6a0bad.
