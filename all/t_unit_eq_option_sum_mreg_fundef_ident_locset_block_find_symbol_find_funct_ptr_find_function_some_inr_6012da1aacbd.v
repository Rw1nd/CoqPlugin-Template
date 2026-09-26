(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_find_function_inr_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6012da1aacbd.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_find_function_inr_some:
  forall ge symb rs b fd,
    Genv.find_symbol ge symb = Some b ->
    Genv.find_funct_ptr ge b = Some fd ->
    find_function ge (inr symb) rs = Some fd.
Proof.
  intros ge symb rs b fd Hsym Hfun.
  unfold find_function.
  rewrite Hsym.
  exact Hfun.
Qed.

End CoqLoad_6012da1aacbd.
