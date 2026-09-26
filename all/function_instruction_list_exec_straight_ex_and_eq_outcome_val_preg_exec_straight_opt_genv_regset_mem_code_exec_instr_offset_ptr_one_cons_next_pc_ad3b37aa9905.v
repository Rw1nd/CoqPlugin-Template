(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: exec_straight_inv_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ad3b37aa9905.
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


(* Extracted target lemma. *)
Lemma exec_straight_inv_lemma:
  forall ge fn i c rs1 m1 c' rs3 m3,
    exec_straight ge fn (i :: c) rs1 m1 c' rs3 m3 ->
    exists rs2 m2,
      exec_instr ge fn i rs1 m1 = Next rs2 m2 /\
      rs2 # PC = Val.offset_ptr (rs1 # PC) Ptrofs.one /\
      exec_straight_opt ge fn c rs2 m2 c' rs3 m3.
Proof.
  intros ge fn i c rs1 m1 c' rs3 m3 H.
  inversion H; subst.
  - eexists; eexists.
    split; [eauto |].
    split; [eauto |].
    constructor.
  - eexists; eexists.
    split; [eauto |].
    split; [eauto |].
    constructor 2; eauto.
Qed.

End CoqLoad_ad3b37aa9905.
