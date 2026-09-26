(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: eval_builtin_arg_BA_addptr_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_216d0a024f98.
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
Lemma eval_builtin_arg_BA_addptr_inv :
  forall a1 a2 v,
    eval_builtin_arg ge sp e m (BA_addptr a1 a2) v ->
    exists v1, exists v2,
      eval_builtin_arg ge sp e m a1 v1 /\
      eval_builtin_arg ge sp e m a2 v2 /\
      v = (if Archi.ptr64 then Val.addl v1 v2 else Val.add v1 v2).
Proof.
  intros.
  inversion H; subst.
  eauto 10.
Qed.

End EvalLemmas.
End CoqLoad_216d0a024f98.
