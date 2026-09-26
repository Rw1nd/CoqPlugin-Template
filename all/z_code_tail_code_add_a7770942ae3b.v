(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: code_tail_trans_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a7770942ae3b.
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
Lemma code_tail_trans_lemma:
  forall pos1 c1 c2,
    code_tail pos1 c1 c2 ->
    forall pos2 c3,
      code_tail pos2 c2 c3 ->
      code_tail (pos1 + pos2) c1 c3.
Proof.
  intros pos1 c1 c2 H12.
  induction H12; intros pos2 c3 H23.
  - replace (0 + pos2) with pos2 by lia. exact H23.
  - replace ((pos + 1) + pos2) with ((pos + pos2) + 1) by lia.
    constructor. eauto.
Qed.

End CoqLoad_a7770942ae3b.
