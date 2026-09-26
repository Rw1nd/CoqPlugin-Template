(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: transf_function_error
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2b02fcaaa71f.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma transf_function_error:
  forall fenv f ctx s I,
    expand_function fenv f initstate = R ctx s I ->
    (Ptrofs.max_unsigned <= st_stksize s)%Z ->
    transf_function fenv f = Error (msg "Inlining: stack too big").
Proof.
  intros.
  unfold transf_function.
  rewrite H.
  destruct (zlt (st_stksize s) Ptrofs.max_unsigned).
  - lia.
  - reflexivity.
Qed.

End CoqLoad_2b02fcaaa71f.
