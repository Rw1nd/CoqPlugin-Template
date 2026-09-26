(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: ret_value_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_91081fa9c6f9.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma ret_value_eq:
  forall A (x: A) s,
    match ret x s with
    | R y _ _ => y
    end = x.
Proof.
  reflexivity.
Qed.

End CoqLoad_91081fa9c6f9.
