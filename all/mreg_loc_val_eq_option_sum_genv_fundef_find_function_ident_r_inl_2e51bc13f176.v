(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_function_inl_extensional
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2e51bc13f176.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_function_inl_extensional :
  forall (ge : Linear.genv) r rs1 rs2,
    rs1 (Locations.R r) = rs2 (Locations.R r) ->
    Linear.find_function ge (inl r) rs1 =
    Linear.find_function ge (inl r) rs2.
Proof.
  intros. unfold Linear.find_function. now rewrite H.
Qed.

End CoqLoad_2e51bc13f176.
