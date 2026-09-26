(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: transf_fundef_internal
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_54cb6b866e65.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma transf_fundef_internal:
  forall fenv f,
    transf_fundef fenv (Internal f) =
    match transf_function fenv f with
    | OK tf => OK (Internal tf)
    | Error msg0 => Error msg0
    end.
Proof.
  intros. unfold transf_fundef. simpl.
  destruct (transf_function fenv f); reflexivity.
Qed.

End CoqLoad_54cb6b866e65.
