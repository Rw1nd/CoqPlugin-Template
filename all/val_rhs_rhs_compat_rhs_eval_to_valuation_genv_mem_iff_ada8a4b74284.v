(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_eval_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ada8a4b74284.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.

Lemma rhs_compat_sym :
  forall r1 r2,
  rhs_compat r1 r2 ->
  rhs_compat r2 r1.
Proof.
  intros r1 r2 H.
  inversion H; subst; constructor.
Qed.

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
Lemma rhs_compat_eval_iff :
  forall valu ge sp m r1 r2 v,
  rhs_compat r1 r2 ->
  (rhs_eval_to valu ge sp m r1 v <-> rhs_eval_to valu ge sp m r2 v).
Proof.
  intros valu ge sp m r1 r2 v Hcompat.
  split; intro H.
  - eapply rhs_compat_eval; eauto.
  - eapply rhs_compat_eval; eauto.
    apply rhs_compat_sym.
    exact Hcompat.
Qed.

End CoqLoad_ada8a4b74284.
