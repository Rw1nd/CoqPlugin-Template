(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_agree_callee_save_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1a1953d41220.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_agree_callee_save_refl :
  forall ls, agree_callee_save ls ls.
Proof.
  unfold agree_callee_save; intros ls l _; reflexivity.
Qed.

End CoqLoad_1a1953d41220.
