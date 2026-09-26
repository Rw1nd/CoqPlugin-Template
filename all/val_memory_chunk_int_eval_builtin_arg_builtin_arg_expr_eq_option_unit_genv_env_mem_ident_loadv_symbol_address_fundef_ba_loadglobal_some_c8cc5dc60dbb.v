(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: eval_builtin_arg_BA_loadglobal_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c8cc5dc60dbb.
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
Lemma eval_builtin_arg_BA_loadglobal_inv :
  forall chunk id ofs v,
    eval_builtin_arg ge sp e m (BA_loadglobal chunk id ofs) v ->
    Mem.loadv chunk m (Genv.symbol_address ge id ofs) = Some v.
Proof.
  intros.
  inversion H; subst; auto.
Qed.

End EvalLemmas.
End CoqLoad_c8cc5dc60dbb.
