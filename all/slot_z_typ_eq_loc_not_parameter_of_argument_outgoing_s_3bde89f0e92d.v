(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_parameter_of_argument_non_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3bde89f0e92d.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_parameter_of_argument_non_outgoing :
  forall sl ofs ty,
  sl <> Outgoing ->
  parameter_of_argument (S sl ofs ty) = S sl ofs ty.
Proof.
  intros sl ofs ty H.
  destruct sl; simpl in *; try reflexivity; contradiction.
Qed.

End CoqLoad_3bde89f0e92d.
