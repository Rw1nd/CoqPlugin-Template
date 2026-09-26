(* Source: extracted_lemmas-gpt/compcert/compcert_5_backend_CminorSel.v
   Target lemma: call_cont_Kcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0d17b465e5b3.
Require Import Recdef.

From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Events.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Cminor.

From compcert Require Import Op.

From compcert Require Import Globalenvs.

From compcert Require Import Smallstep.

From compcert.backend Require Import CminorSel.

Require Import List.

Import ListNotations.


(* Extracted target lemma. *)
Lemma call_cont_Kcall :
  forall optid f sp e k,
    call_cont (Kcall optid f sp e k) = Kcall optid f sp e k.
Proof.
  reflexivity.
Qed.

End CoqLoad_0d17b465e5b3.
