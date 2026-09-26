(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_function_inr_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_65a5f2e44b72.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_function_inr_none :
  forall (ge : Linear.genv) id rs,
    Genv.find_symbol ge id = None ->
    Linear.find_function ge (inr id) rs = None.
Proof.
  intros. unfold Linear.find_function. rewrite H. reflexivity.
Qed.

End CoqLoad_65a5f2e44b72.
