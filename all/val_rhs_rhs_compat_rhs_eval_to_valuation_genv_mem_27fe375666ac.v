(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_eval
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_27fe375666ac.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_eval :
  forall valu ge sp m r1 r2 v,
  rhs_compat r1 r2 ->
  rhs_eval_to valu ge sp m r1 v ->
  rhs_eval_to valu ge sp m r2 v.
Proof.
  intros valu ge sp m r1 r2 v Hcompat Heval.
  inversion Hcompat; subst; inversion Heval; subst; econstructor; eauto.
Qed.

End CoqLoad_27fe375666ac.
