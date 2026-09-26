(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_parameter_of_argument_outgoing
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0ea18524305c.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_parameter_of_argument_outgoing :
  forall ofs ty,
  parameter_of_argument (S Outgoing ofs ty) = S Incoming ofs ty.
Proof.
  reflexivity.
Qed.

End CoqLoad_0ea18524305c.
