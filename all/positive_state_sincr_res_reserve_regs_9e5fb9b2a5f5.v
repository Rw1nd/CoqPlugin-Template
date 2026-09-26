(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: reserve_regs_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9e5fb9b2a5f5.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma reserve_regs_sincr:
  forall n s,
    sincr s
      (match reserve_regs n s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (reserve_regs n s). assumption.
Qed.

End CoqLoad_9e5fb9b2a5f5.
