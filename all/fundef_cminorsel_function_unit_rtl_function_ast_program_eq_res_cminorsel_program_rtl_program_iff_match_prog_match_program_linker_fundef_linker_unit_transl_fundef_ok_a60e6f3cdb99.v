(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_match_prog_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a60e6f3cdb99.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_match_prog_unfold :
  forall (p : CminorSel.program) (tp : RTL.program),
    match_prog p tp <->
    match_program (fun cu f tf => transl_fundef f = OK tf) eq p tp.
Proof.
  intros.
  unfold match_prog.
  split; trivial.
Qed.

End CoqLoad_a60e6f3cdb99.
