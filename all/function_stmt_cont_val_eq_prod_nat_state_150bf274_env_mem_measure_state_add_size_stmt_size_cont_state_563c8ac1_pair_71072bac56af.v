(* Source: extracted_lemmas-gpt/compcert/compcert_26_backend_RTLgenproof.v
   Target lemma: user_measure_state_state
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_71072bac56af.
From Coq Require Import Wellfounded.

From compcert Require Import Coqlib Maps AST Linking.

From compcert Require Import Integers Values Memory Events Smallstep Globalenvs.

From compcert Require Import Switch Registers Cminor Op CminorSel RTL.

From compcert Require Import RTLgen RTLgenspec.

From compcert.backend Require Import RTLgenproof.

From compcert Require Import Errors.

Require Import Lia.


(* Extracted target lemma. *)
Lemma user_measure_state_state :
  forall (f : CminorSel.function) s k sp e m,
    measure_state (CminorSel.State f s k sp e m) =
    (Nat.add (size_stmt s) (size_cont k), size_stmt s).
Proof.
  reflexivity.
Qed.

End CoqLoad_71072bac56af.
