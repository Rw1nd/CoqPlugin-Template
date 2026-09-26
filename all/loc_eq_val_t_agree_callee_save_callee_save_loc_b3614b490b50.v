(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_agree_callee_save_ext
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b3614b490b50.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_agree_callee_save_ext :
  forall ls1 ls2 l,
  agree_callee_save ls1 ls2 ->
  callee_save_loc l ->
  ls1 l = ls2 l.
Proof.
  intros ls1 ls2 l Hagree Hl.
  apply Hagree; exact Hl.
Qed.

End CoqLoad_b3614b490b50.
