(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_zcmp_swap
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_88f768711c1a.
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
Lemma vd_zcmp_swap :
  forall c x y, zcmp (swap_comparison c) x y = zcmp c y x.
Proof.
  intros c x y.
  destruct c; unfold zcmp, swap_comparison; simpl; try reflexivity.
  - (* Ceq *)
    unfold zeq, proj_sumbool.
    destruct (Z.eq_dec x y) as [Hxy | Hxy];
    destruct (Z.eq_dec y x) as [Hyx | Hyx]; simpl;
      [ reflexivity
      | exfalso; apply Hyx; symmetry; exact Hxy
      | exfalso; apply Hxy; symmetry; exact Hyx
      | reflexivity ].
  - (* Cne *)
    unfold zeq, proj_sumbool.
    destruct (Z.eq_dec x y) as [Hxy | Hxy];
    destruct (Z.eq_dec y x) as [Hyx | Hyx]; simpl;
      [ reflexivity
      | exfalso; apply Hyx; symmetry; exact Hxy
      | exfalso; apply Hxy; symmetry; exact Hyx
      | reflexivity ].
Qed.

End CoqLoad_88f768711c1a.
