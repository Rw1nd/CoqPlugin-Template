(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_pge_plub_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f7805ed0a003.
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

Lemma vd_plub_comm :
  forall p q, plub p q = plub q p.
Proof.
  intros p q; destruct p; destruct q; simpl;
  repeat match goal with
  | |- context[ident_eq ?x ?y] => destruct (ident_eq x y); subst; simpl
  | |- context[Ptrofs.eq_dec ?x ?y] => destruct (Ptrofs.eq_dec x y); subst; simpl
  end; try contradiction; reflexivity.
Qed.

Lemma vd_pge_plub_left :
  forall p q, pge (plub p q) p.
Proof.
  intros p q; destruct p; destruct q; simpl;
  repeat match goal with
  | |- context[ident_eq ?x ?y] => destruct (ident_eq x y); subst; simpl
  | |- context[Ptrofs.eq_dec ?x ?y] => destruct (Ptrofs.eq_dec x y); subst; simpl
  end; try contradiction; constructor.
Qed.


(* Extracted target lemma. *)
Lemma vd_pge_plub_right :
  forall p q, pge (plub p q) q.
Proof.
  intros p q.
  rewrite vd_plub_comm.
  apply vd_pge_plub_left.
Qed.

End CoqLoad_f7805ed0a003.
