(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: size_fenv_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1275af972697.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma size_fenv_unfold:
  forall fenv,
    size_fenv fenv = PTree_Properties.cardinal fenv.
Proof.
  reflexivity.
Qed.

End CoqLoad_1275af972697.
