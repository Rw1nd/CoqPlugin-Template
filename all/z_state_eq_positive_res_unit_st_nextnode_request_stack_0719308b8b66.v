(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: request_stack_nextnode
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0719308b8b66.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma request_stack_nextnode:
  forall sz s,
    st_nextnode
      (match request_stack sz s with
       | R _ s' _ => s'
       end) = st_nextnode s.
Proof.
  reflexivity.
Qed.

End CoqLoad_0719308b8b66.
