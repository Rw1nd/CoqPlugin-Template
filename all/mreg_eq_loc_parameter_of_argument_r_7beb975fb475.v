(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_parameter_of_argument_R
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7beb975fb475.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_parameter_of_argument_R :
  forall r, parameter_of_argument (R r) = R r.
Proof.
  reflexivity.
Qed.

End CoqLoad_7beb975fb475.
