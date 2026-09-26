(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_callee_save_loc_outgoing_not
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2009e96e68b0.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_callee_save_loc_outgoing_not :
  forall ofs ty, ~ callee_save_loc (S Outgoing ofs ty).
Proof.
  intros ofs ty; simpl; congruence.
Qed.

End CoqLoad_2009e96e68b0.
