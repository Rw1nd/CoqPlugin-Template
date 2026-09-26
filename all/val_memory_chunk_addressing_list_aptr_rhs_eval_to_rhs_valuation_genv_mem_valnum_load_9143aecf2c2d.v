(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_eval_to_load_change_p
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9143aecf2c2d.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma rhs_compat_eval :
  forall valu ge sp m r1 r2 v,
  rhs_compat r1 r2 ->
  rhs_eval_to valu ge sp m r1 v ->
  rhs_eval_to valu ge sp m r2 v.
Proof.
  intros valu ge sp m r1 r2 v Hcompat Heval.
  inversion Hcompat; subst; inversion Heval; subst; econstructor; eauto.
Qed.


(* Extracted target lemma. *)
Lemma rhs_eval_to_load_change_p :
  forall valu ge sp m chunk addr vl p1 p2 v,
  rhs_eval_to valu ge sp m (Load chunk addr vl p1) v ->
  rhs_eval_to valu ge sp m (Load chunk addr vl p2) v.
Proof.
  intros valu ge sp m chunk addr vl p1 p2 v H.
  eapply rhs_compat_eval.
  - constructor.
  - exact H.
Qed.

End CoqLoad_9143aecf2c2d.
