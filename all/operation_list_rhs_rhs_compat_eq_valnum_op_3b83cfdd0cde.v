(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_op_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b83cfdd0cde.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_op_inv :
  forall op vl r,
  rhs_compat (Op op vl) r ->
  r = Op op vl.
Proof.
  intros op vl r H.
  inversion H; reflexivity.
Qed.

End CoqLoad_3b83cfdd0cde.
