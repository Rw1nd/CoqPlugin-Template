(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_function_inl_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c90cf5adf0cc.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_function_inl_some :
  forall (ge : Linear.genv) r rs fd,
    Genv.find_funct ge (rs (Locations.R r)) = Some fd ->
    Linear.find_function ge (inl r) rs = Some fd.
Proof.
  intros. exact H.
Qed.

End CoqLoad_c90cf5adf0cc.
