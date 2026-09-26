(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_provenance_offset_ptr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_73746fa7edcc.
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

Lemma vd_poffset_padd :
  forall p n, poffset (padd p n) = poffset p.
Proof.
  destruct p; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma vd_provenance_offset_ptr :
  forall v n, provenance (offset_ptr v n) = provenance v.
Proof.
  intros v n; destruct v; simpl; try reflexivity;
  rewrite vd_poffset_padd; reflexivity.
Qed.

End CoqLoad_73746fa7edcc.
