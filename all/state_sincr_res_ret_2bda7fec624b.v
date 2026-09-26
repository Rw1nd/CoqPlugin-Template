(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: ret_sincr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2bda7fec624b.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma ret_sincr:
  forall A (x: A) s,
    sincr s
      (match ret x s with
       | R _ s' _ => s'
       end).
Proof.
  intros. destruct (ret x s). assumption.
Qed.

End CoqLoad_2bda7fec624b.
