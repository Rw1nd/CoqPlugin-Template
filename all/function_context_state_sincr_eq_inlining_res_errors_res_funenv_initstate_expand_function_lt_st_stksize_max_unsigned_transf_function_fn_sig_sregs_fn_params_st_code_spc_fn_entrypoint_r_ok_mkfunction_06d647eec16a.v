(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: transf_function_ok
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06d647eec16a.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma transf_function_ok:
  forall fenv f ctx s I,
    expand_function fenv f initstate = R ctx s I ->
    (st_stksize s < Ptrofs.max_unsigned)%Z ->
    transf_function fenv f =
    OK (mkfunction f.(fn_sig) (sregs ctx f.(fn_params))
         (st_stksize s) (st_code s) (spc ctx f.(fn_entrypoint))).
Proof.
  intros.
  unfold transf_function.
  rewrite H.
  destruct (zlt (st_stksize s) Ptrofs.max_unsigned).
  - reflexivity.
  - lia.
Qed.

End CoqLoad_06d647eec16a.
