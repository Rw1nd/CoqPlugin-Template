(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_callee_save_loc_non_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d51f62b600a9.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_callee_save_loc_non_outgoing :
  forall sl ofs ty, sl <> Outgoing -> callee_save_loc (S sl ofs ty).
Proof.
  intros sl ofs ty H; simpl; exact H.
Qed.

End CoqLoad_d51f62b600a9.
