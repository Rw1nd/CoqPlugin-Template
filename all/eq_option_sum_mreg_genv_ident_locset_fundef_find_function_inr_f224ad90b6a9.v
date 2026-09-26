(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_function_inr_invariant
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f224ad90b6a9.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_function_inr_invariant :
  forall (ge : Linear.genv) id rs1 rs2,
    Linear.find_function ge (inr id) rs1 =
    Linear.find_function ge (inr id) rs2.
Proof.
  intros. unfold Linear.find_function.
  destruct (Genv.find_symbol ge id); reflexivity.
Qed.

End CoqLoad_f224ad90b6a9.
