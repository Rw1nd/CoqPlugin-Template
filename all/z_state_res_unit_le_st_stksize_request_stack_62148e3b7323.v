(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: request_stack_old_le
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_62148e3b7323.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma request_stack_old_le:
  forall sz s,
    (st_stksize s <=
     st_stksize
       (match request_stack sz s with
        | R _ s' _ => s'
        end))%Z.
Proof.
  intros. unfold request_stack. simpl. apply Z.le_max_l.
Qed.

End CoqLoad_62148e3b7323.
