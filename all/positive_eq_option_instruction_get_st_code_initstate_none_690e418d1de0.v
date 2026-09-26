(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: initstate_code_lookup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_690e418d1de0.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma initstate_code_lookup:
  forall pc,
    PTree.get pc (st_code initstate) = None.
Proof.
  intros. unfold initstate. simpl. apply PTree.gempty.
Qed.

End CoqLoad_690e418d1de0.
