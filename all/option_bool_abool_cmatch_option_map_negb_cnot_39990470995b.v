(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmatch_cnot
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_39990470995b.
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


(* Extracted target lemma. *)
Lemma vd_cmatch_cnot :
  forall ob ab, cmatch ob ab -> cmatch (option_map negb ob) (cnot ab).
Proof.
  intros ob ab H.
  destruct ab; inversion H; subst; simpl; constructor.
Qed.

End CoqLoad_39990470995b.
