(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: request_stack_req_le
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4696c20db708.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma request_stack_req_le:
  forall sz s,
    (sz <=
     st_stksize
       (match request_stack sz s with
        | R _ s' _ => s'
        end))%Z.
Proof.
  intros. unfold request_stack. simpl. apply Z.le_max_r.
Qed.

End CoqLoad_4696c20db708.
