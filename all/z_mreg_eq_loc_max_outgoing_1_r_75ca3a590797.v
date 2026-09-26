(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_max_outgoing_1_R
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_75ca3a590797.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_max_outgoing_1_R :
  forall accu r, max_outgoing_1 accu (R r) = accu.
Proof.
  reflexivity.
Qed.

End CoqLoad_75ca3a590797.
