(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_cmatch_resolve_branch
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bd2249ca2c7c.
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
Lemma vd_cmatch_resolve_branch :
  forall ob ab b,
    cmatch ob ab ->
    resolve_branch ab = Some b ->
    ob = None \/ ob = Some b.
Proof.
  intros ob ab b H Hres.
  destruct ab; inversion H; subst; simpl in Hres; try discriminate.
  - inversion Hres; subst. right. reflexivity.
  - inversion Hres; subst. left. reflexivity.
  - inversion Hres; subst. right. reflexivity.
Qed.

End CoqLoad_bd2249ca2c7c.
