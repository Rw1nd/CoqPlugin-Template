(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: find_label_some_inv_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_68e09117bd8a.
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
Lemma find_label_some_inv_lemma:
  forall lbl i c c',
    find_label lbl (i :: c) = Some c' ->
    (is_label lbl i = true /\ c' = c) \/
    (is_label lbl i = false /\ find_label lbl c = Some c').
Proof.
  intros lbl i c c' H.
  simpl in H.
  destruct (is_label lbl i) eqn:Hi.
  - left. inversion H; subst. auto.
  - right. auto.
Qed.

End CoqLoad_68e09117bd8a.
