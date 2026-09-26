(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_agree_callee_save_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_90f022afd29d.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_agree_callee_save_eq :
  forall ls1 ls2,
  (forall l, ls1 l = ls2 l) ->
  agree_callee_save ls1 ls2.
Proof.
  unfold agree_callee_save; intros ls1 ls2 H l _.
  apply H.
Qed.

End CoqLoad_90f022afd29d.
