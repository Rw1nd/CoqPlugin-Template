(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_callee_save_loc_parameter_of_argument_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f3f1c0048023.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_callee_save_loc_parameter_of_argument_stack :
  forall sl ofs ty,
  callee_save_loc (parameter_of_argument (S sl ofs ty)).
Proof.
  intros sl ofs ty.
  destruct sl; simpl; congruence.
Qed.

End CoqLoad_f3f1c0048023.
