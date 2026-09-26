(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: exec_straight_opt_is_tail_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_06c5fdf9cb72.
From compcert Require Import Coqlib.

From compcert Require Intv.

From compcert Require Import AST.

From compcert Require Import Errors.

From compcert Require Import Integers.

From compcert Require Import Floats.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Globalenvs.

From compcert Require Import Events.

From compcert Require Import Smallstep.

From compcert Require Import Locations.

From compcert Require Import Mach.

From compcert Require Import Asm.

From compcert Require Import Asmgen.

From compcert Require Import Conventions.

From compcert Require Import backend.Asmgenproof0.

Require Import Lia.

Require Import List.

Open Scope list_scope.

Lemma exec_straight_is_tail_lemma:
  forall ge fn c1 rs1 m1 c2 rs2 m2,
    exec_straight ge fn c1 rs1 m1 c2 rs2 m2 ->
    is_tail c2 c1.
Proof.
  intros ge fn c1 rs1 m1 c2 rs2 m2 H.
  induction H.
  - eapply is_tail_cons; eauto. apply is_tail_refl.
  - eapply is_tail_cons; eauto.
Qed.


(* Extracted target lemma. *)
Lemma exec_straight_opt_is_tail_lemma:
  forall ge fn c1 rs1 m1 c2 rs2 m2,
    exec_straight_opt ge fn c1 rs1 m1 c2 rs2 m2 ->
    is_tail c2 c1.
Proof.
  intros ge fn c1 rs1 m1 c2 rs2 m2 H.
  destruct H.
  - apply is_tail_refl.
  - eapply exec_straight_is_tail_lemma; eauto.
Qed.

End CoqLoad_06c5fdf9cb72.
