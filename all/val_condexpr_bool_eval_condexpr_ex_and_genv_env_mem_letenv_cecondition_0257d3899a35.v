(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: eval_condexpr_CEcondition_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0257d3899a35.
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


(* Extracted target lemma. *)
Lemma eval_condexpr_CEcondition_inv :
  forall le a b c v,
    eval_condexpr ge sp e m le (CEcondition a b c) v ->
    exists vb,
      eval_condexpr ge sp e m le a vb /\
      eval_condexpr ge sp e m le (if vb then b else c) v.
Proof.
  intros.
  inversion H; subst.
  eauto.
Qed.

End EvalLemmas.
End CoqLoad_0257d3899a35.
