(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: exec_straight_opt_trans_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_990cffba01c4.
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

Lemma exec_straight_trans_lemma:
  forall ge fn c1 rs1 m1 c2 rs2 m2 c3 rs3 m3,
    exec_straight ge fn c1 rs1 m1 c2 rs2 m2 ->
    exec_straight ge fn c2 rs2 m2 c3 rs3 m3 ->
    exec_straight ge fn c1 rs1 m1 c3 rs3 m3.
Proof.
  intros ge fn c1 rs1 m1 c2 rs2 m2 c3 rs3 m3 H12 H23.
  induction H12.
  - econstructor 2; eauto.
  - econstructor 2; eauto.
Qed.


(* Extracted target lemma. *)
Lemma exec_straight_opt_trans_lemma:
  forall ge fn c1 rs1 m1 c2 rs2 m2 c3 rs3 m3,
    exec_straight_opt ge fn c1 rs1 m1 c2 rs2 m2 ->
    exec_straight_opt ge fn c2 rs2 m2 c3 rs3 m3 ->
    exec_straight_opt ge fn c1 rs1 m1 c3 rs3 m3.
Proof.
  intros ge fn c1 rs1 m1 c2 rs2 m2 c3 rs3 m3 H12 H23.
  destruct H12.
  - assumption.
  - destruct H23.
    + constructor 2. assumption.
    + constructor 2. eapply exec_straight_trans_lemma; eauto.
Qed.

End CoqLoad_990cffba01c4.
