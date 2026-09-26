(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: size_fenv_remove_lt
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_703cac56d4ab.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma size_fenv_remove_lt:
  forall fenv id f (P: PTree.get id fenv = Some f),
    (size_fenv (PTree.remove id fenv) < size_fenv fenv)%nat.
Proof.
  intros. unfold size_fenv. exact (PTree_Properties.cardinal_remove P).
Qed.

End CoqLoad_703cac56d4ab.
