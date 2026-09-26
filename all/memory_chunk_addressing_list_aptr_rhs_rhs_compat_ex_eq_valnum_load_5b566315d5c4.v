(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_load_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5b566315d5c4.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_load_inv :
  forall chunk addr vl p r,
  rhs_compat (Load chunk addr vl p) r ->
  exists p', r = Load chunk addr vl p'.
Proof.
  intros chunk addr vl p r H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_5b566315d5c4.
