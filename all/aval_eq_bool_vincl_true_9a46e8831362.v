(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_vincl_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a46e8831362.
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

Lemma vd_pincl_refl :
  forall p, pincl p p = true.
Proof.
  intros p; destruct p; simpl; try reflexivity;
  repeat match goal with
  | |- context[peq ?x ?x] => destruct (peq x x); [|contradiction]
  | |- context[Ptrofs.eq_dec ?x ?x] => destruct (Ptrofs.eq_dec x x); [|contradiction]
  end; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma vd_vincl_refl :
  forall v, vincl v v = true.
Proof.
  intros v.
  destruct v as [|i|i|p n|p n|i|f|f|p|p|p]; simpl.
  - reflexivity.
  - destruct (Int.eq_dec i i); [reflexivity|contradiction].
  - destruct (Int.eq_dec i i); [reflexivity|contradiction].
  - destruct (zle n n); [rewrite vd_pincl_refl; reflexivity|lia].
  - destruct (zle n n); [rewrite vd_pincl_refl; reflexivity|lia].
  - destruct (Int64.eq_dec i i); [reflexivity|contradiction].
  - destruct (Float.eq_dec f f); [reflexivity|contradiction].
  - destruct (Float32.eq_dec f f); [reflexivity|contradiction].
  - rewrite vd_pincl_refl; reflexivity.
  - rewrite vd_pincl_refl; reflexivity.
  - rewrite vd_pincl_refl; reflexivity.
Qed.

End CoqLoad_9a46e8831362.
