(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: code_tail_inv_cons_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b5c80421392e.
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
Lemma code_tail_inv_cons_lemma:
  forall p i c1 c2,
    code_tail p (i :: c1) c2 ->
    (p = 0 /\ c2 = i :: c1) \/
    (exists p', p = p' + 1 /\ code_tail p' c1 c2).
Proof.
  intros p i c1 c2 H.
  inversion H; subst.
  - left. auto.
  - right. eexists. split; eauto.
Qed.

End CoqLoad_b5c80421392e.
