(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_valnums_rhs
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3e8ecbb72cc9.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_valnums_rhs :
  forall r1 r2,
  rhs_compat r1 r2 ->
  valnums_rhs r1 = valnums_rhs r2.
Proof.
  intros r1 r2 H.
  inversion H; reflexivity.
Qed.

End CoqLoad_3e8ecbb72cc9.
