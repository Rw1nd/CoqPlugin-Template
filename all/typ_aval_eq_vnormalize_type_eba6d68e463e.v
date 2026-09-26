(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_vnormalize_type_idem
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eba6d68e463e.
From Coq Require Import FunInd Zwf.

From compcert Require Import Coqlib Maps Zbits Integers Floats Lattice.

From compcert Require Import Compopts AST.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers RTL.

From compcert Require Import Conventions1.

Require Import Lia.

From compcert Require Import ValueDomain.

Import AVal.

Local Open Scope Z_scope.

Lemma vd_add_undef_idem :
  forall x, add_undef (add_undef x) = add_undef x.
Proof.
  intros x; destruct x; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma vd_vnormalize_type_idem :
  forall ty v, vnormalize_type ty (vnormalize_type ty v) = vnormalize_type ty v.
Proof.
  intros ty v; destruct v; destruct ty; simpl;
  try rewrite vd_add_undef_idem; reflexivity.
Qed.

End CoqLoad_eba6d68e463e.
