(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f21fe131b308.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_trans :
  forall r1 r2 r3,
  rhs_compat r1 r2 ->
  rhs_compat r2 r3 ->
  rhs_compat r1 r3.
Proof.
  intros r1 r2 r3 H12 H23.
  inversion H12; subst; inversion H23; subst; constructor.
Qed.

End CoqLoad_f21fe131b308.
