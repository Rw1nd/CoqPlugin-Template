(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: initial_state_not_final
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5d327717d29b.
Require Import Recdef.

From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Events.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Cminor.

From compcert Require Import Op.

From compcert Require Import Globalenvs.

From compcert Require Import Smallstep.

From compcert.backend Require Import CminorSel.

Require Import List.

Import ListNotations.

Section EvalLemmas.

Variable ge: genv.

Variable sp: val.

Variable e: env.

Variable m: mem.

End EvalLemmas.


(* Extracted target lemma. *)
Lemma initial_state_not_final :
  forall p st r,
    initial_state p st ->
    ~ final_state st r.
Proof.
  intros p st r Hinit Hfinal.
  inversion Hinit; subst.
  inversion Hfinal.
Qed.

End CoqLoad_5d327717d29b.
