(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_function_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9b9e3635b8c2.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_function_inl :
  forall (ge : Linear.genv) r rs,
    Linear.find_function ge (inl r) rs = Genv.find_funct ge (rs (Locations.R r)).
Proof.
  intros. reflexivity.
Qed.

End CoqLoad_9b9e3635b8c2.
