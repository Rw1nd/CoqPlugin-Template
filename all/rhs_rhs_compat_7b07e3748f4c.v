(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7b07e3748f4c.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_sym :
  forall r1 r2,
  rhs_compat r1 r2 ->
  rhs_compat r2 r1.
Proof.
  intros r1 r2 H.
  inversion H; subst; constructor.
Qed.

End CoqLoad_7b07e3748f4c.
