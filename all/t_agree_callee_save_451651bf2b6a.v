(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_agree_callee_save_trans
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_451651bf2b6a.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_agree_callee_save_trans :
  forall ls1 ls2 ls3,
  agree_callee_save ls1 ls2 ->
  agree_callee_save ls2 ls3 ->
  agree_callee_save ls1 ls3.
Proof.
  unfold agree_callee_save; intros ls1 ls2 ls3 H12 H23 l Hl.
  rewrite H12 by exact Hl.
  apply H23; exact Hl.
Qed.

End CoqLoad_451651bf2b6a.
