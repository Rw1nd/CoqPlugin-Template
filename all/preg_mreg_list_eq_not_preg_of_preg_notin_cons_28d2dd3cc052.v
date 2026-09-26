(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: preg_notin_cons_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_28d2dd3cc052.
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
Lemma preg_notin_cons_lemma:
  forall p r rl,
    p <> preg_of r ->
    preg_notin p rl ->
    preg_notin p (r :: rl).
Proof.
  intros p r rl Hhead Htail.
  destruct rl as [|r1 rl'].
  - simpl. exact Hhead.
  - simpl. split; assumption.
Qed.

End CoqLoad_28d2dd3cc052.
