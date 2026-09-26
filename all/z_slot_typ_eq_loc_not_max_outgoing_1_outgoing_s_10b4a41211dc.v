(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_max_outgoing_1_non_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_10b4a41211dc.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_max_outgoing_1_non_outgoing :
  forall accu sl ofs ty,
  sl <> Outgoing ->
  max_outgoing_1 accu (S sl ofs ty) = accu.
Proof.
  intros accu sl ofs ty H.
  destruct sl; simpl in *; try reflexivity; contradiction.
Qed.

End CoqLoad_10b4a41211dc.
