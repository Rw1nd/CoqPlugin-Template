(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_find_function_inr_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_804db8e70248.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_find_function_inr_none:
  forall ge symb rs,
    Genv.find_symbol ge symb = None ->
    find_function ge (inr symb) rs = None.
Proof.
  intros ge symb rs H.
  unfold find_function.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_804db8e70248.
