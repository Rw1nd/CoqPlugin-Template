(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_callee_save_loc_S_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_651467ef6f16.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_callee_save_loc_S_iff :
  forall sl ofs ty, callee_save_loc (S sl ofs ty) <-> sl <> Outgoing.
Proof.
  intros sl ofs ty; simpl; split; auto.
Qed.

End CoqLoad_651467ef6f16.
