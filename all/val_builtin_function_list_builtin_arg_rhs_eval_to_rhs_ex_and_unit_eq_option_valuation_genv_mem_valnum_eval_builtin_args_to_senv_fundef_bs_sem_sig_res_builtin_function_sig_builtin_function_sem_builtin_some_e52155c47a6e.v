(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_eval_to_builtin_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e52155c47a6e.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_eval_to_builtin_inv :
  forall valu ge sp m bf args v,
  rhs_eval_to valu ge sp m (Builtin bf args) v ->
  exists vargs,
    eval_builtin_args ge valu sp m args vargs /\
    builtin_function_sem bf vargs = Some v.
Proof.
  intros valu ge sp m bf args v H.
  inversion H; subst.
  exists vargs.
  split; assumption.
Qed.

End CoqLoad_e52155c47a6e.
