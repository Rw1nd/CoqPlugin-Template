(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_provenance_vnormalize_type
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_74d53d108bda.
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

Lemma vd_add_undef_provenance :
  forall x, provenance (add_undef x) = provenance x.
Proof.
  intros x; destruct x; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma vd_provenance_vnormalize_type :
  forall ty v, provenance (vnormalize_type ty v) = provenance v.
Proof.
  intros ty v; destruct v; destruct ty; simpl;
  try rewrite vd_add_undef_provenance; reflexivity.
Qed.

End CoqLoad_74d53d108bda.
