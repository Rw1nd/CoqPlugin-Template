(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: reserve_regs_nextnode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_541377ef575e.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma reserve_regs_nextnode:
  forall n s,
    st_nextnode
      (match reserve_regs n s with
       | R _ s' _ => s'
       end) = st_nextnode s.
Proof.
  reflexivity.
Qed.

End CoqLoad_541377ef575e.
