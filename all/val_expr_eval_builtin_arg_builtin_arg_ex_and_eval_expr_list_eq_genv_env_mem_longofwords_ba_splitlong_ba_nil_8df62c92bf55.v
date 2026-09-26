(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: eval_builtin_arg_BA_splitlong_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8df62c92bf55.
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
Lemma eval_builtin_arg_BA_splitlong_inv :
  forall a1 a2 v,
    eval_builtin_arg ge sp e m (BA_splitlong (BA a1) (BA a2)) v ->
    exists v1, exists v2,
      eval_expr ge sp e m nil a1 v1 /\
      eval_expr ge sp e m nil a2 v2 /\
      v = Val.longofwords v1 v2.
Proof.
  intros.
  inversion H; subst.
  eauto 10.
Qed.

End EvalLemmas.
End CoqLoad_8df62c92bf55.
