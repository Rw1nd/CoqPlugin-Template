(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_agree_callee_save_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fc9c0f9c1e3b.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_agree_callee_save_sym :
  forall ls1 ls2, agree_callee_save ls1 ls2 -> agree_callee_save ls2 ls1.
Proof.
  unfold agree_callee_save; intros ls1 ls2 H l Hl.
  symmetry; apply H; exact Hl.
Qed.

End CoqLoad_fc9c0f9c1e3b.
