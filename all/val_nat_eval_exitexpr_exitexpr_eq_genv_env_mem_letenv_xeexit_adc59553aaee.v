(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: eval_exitexpr_XEexit_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_adc59553aaee.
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
Lemma eval_exitexpr_XEexit_inv :
  forall le x y,
    eval_exitexpr ge sp e m le (XEexit x) y ->
    y = x.
Proof.
  intros.
  inversion H; subst; auto.
Qed.

End EvalLemmas.
End CoqLoad_adc59553aaee.
