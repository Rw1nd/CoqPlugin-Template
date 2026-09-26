(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: tail_nolabel_refl_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_81fe42d08167.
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
Lemma tail_nolabel_refl_lemma:
  forall c,
    tail_nolabel c c.
Proof.
  intros c.
  unfold tail_nolabel.
  split.
  - apply is_tail_refl.
  - intros lbl. reflexivity.
Qed.

End CoqLoad_81fe42d08167.
