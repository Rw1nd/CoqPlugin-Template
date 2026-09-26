(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: request_stack_stksize
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4de63a99d690.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma request_stack_stksize:
  forall sz s,
    st_stksize
      (match request_stack sz s with
       | R _ s' _ => s'
       end) = Z.max (st_stksize s) sz.
Proof.
  reflexivity.
Qed.

End CoqLoad_4de63a99d690.
