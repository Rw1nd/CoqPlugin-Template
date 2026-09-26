(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_find_function_inl_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_af994fb47675.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_find_function_inl_some:
  forall ge r rs fd,
    Genv.find_funct ge (rs (R r)) = Some fd ->
    find_function ge (inl r) rs = Some fd.
Proof.
  intros ge r rs fd H.
  unfold find_function.
  exact H.
Qed.

End CoqLoad_af994fb47675.
