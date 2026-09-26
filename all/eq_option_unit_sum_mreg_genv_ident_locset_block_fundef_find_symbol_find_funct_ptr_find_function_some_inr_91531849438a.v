(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_function_inr_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_91531849438a.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_function_inr_some :
  forall (ge : Linear.genv) id rs b fd,
    Genv.find_symbol ge id = Some b ->
    Genv.find_funct_ptr ge b = Some fd ->
    Linear.find_function ge (inr id) rs = Some fd.
Proof.
  intros. unfold Linear.find_function. rewrite H. exact H0.
Qed.

End CoqLoad_91531849438a.
