(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_max_outgoing_1_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e991466617b8.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_max_outgoing_1_outgoing :
  forall accu ofs ty,
  max_outgoing_1 accu (S Outgoing ofs ty) = Z.max accu (ofs + typesize ty).
Proof.
  reflexivity.
Qed.

End CoqLoad_e991466617b8.
