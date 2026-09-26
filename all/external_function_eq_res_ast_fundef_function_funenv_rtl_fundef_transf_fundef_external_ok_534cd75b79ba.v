(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: transf_fundef_external
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_534cd75b79ba.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma transf_fundef_external:
  forall fenv ef,
    transf_fundef fenv (External ef) = OK (External ef).
Proof.
  intros. unfold transf_fundef. simpl. reflexivity.
Qed.

End CoqLoad_534cd75b79ba.
