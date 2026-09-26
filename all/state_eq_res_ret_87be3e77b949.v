(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: ret_state_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_87be3e77b949.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma ret_state_eq:
  forall A (x: A) s,
    match ret x s with
    | R _ s' _ => s'
    end = s.
Proof.
  reflexivity.
Qed.

End CoqLoad_87be3e77b949.
