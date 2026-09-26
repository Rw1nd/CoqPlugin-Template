(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: tail_nolabel_find_label_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_643409f9700c.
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
Lemma tail_nolabel_find_label_lemma:
  forall k c lbl,
    tail_nolabel k c ->
    find_label lbl c = find_label lbl k.
Proof.
  intros k c lbl H.
  destruct H as [Htail Hlabels].
  apply Hlabels.
Qed.

End CoqLoad_643409f9700c.
