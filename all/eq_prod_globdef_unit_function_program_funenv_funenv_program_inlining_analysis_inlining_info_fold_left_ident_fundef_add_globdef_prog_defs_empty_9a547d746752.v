(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: funenv_program_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a547d746752.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma funenv_program_unfold:
  forall p,
    funenv_program p =
    let io := inlining_analysis p in
    List.fold_left (add_globdef io) p.(prog_defs) (PTree.empty function).
Proof.
  reflexivity.
Qed.

End CoqLoad_9a547d746752.
