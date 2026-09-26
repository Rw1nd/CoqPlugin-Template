(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_builtin_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_234ee476b817.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_builtin_inv :
  forall bf args r,
  rhs_compat (Builtin bf args) r ->
  r = Builtin bf args.
Proof.
  intros bf args r H.
  inversion H; reflexivity.
Qed.

End CoqLoad_234ee476b817.
