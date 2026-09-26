(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_max_outgoing_1_outgoing_bound
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_eba6f439c0ab.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_max_outgoing_1_outgoing_bound :
  forall accu ofs ty,
  ofs + typesize ty <= max_outgoing_1 accu (S Outgoing ofs ty).
Proof.
  intros accu ofs ty; simpl.
  apply Z.le_max_r.
Qed.

End CoqLoad_eba6f439c0ab.
