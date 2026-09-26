(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: transf_program_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d727ac776562.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma transf_program_unfold:
  forall p,
    transf_program p =
    let fenv := funenv_program p in
    AST.transform_partial_program (transf_fundef fenv) p.
Proof.
  reflexivity.
Qed.

End CoqLoad_d727ac776562.
