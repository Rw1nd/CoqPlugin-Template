(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_parameter_of_argument_idempotent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a094ea94ae6d.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_parameter_of_argument_idempotent :
  forall l,
  parameter_of_argument (parameter_of_argument l) = parameter_of_argument l.
Proof.
  intros l.
  destruct l as [r | sl ofs ty]; simpl; auto.
  destruct sl; simpl; auto.
Qed.

End CoqLoad_a094ea94ae6d.
