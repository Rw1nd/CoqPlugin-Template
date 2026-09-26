(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: exec_straight_opt_refl_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3f64dbd2be91.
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
Lemma exec_straight_opt_refl_lemma:
  forall ge fn c rs m,
    exec_straight_opt ge fn c rs m c rs m.
Proof.
  intros. constructor.
Qed.

End CoqLoad_3f64dbd2be91.
