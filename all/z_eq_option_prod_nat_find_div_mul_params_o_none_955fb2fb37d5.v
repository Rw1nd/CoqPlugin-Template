(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_find_div_mul_params_O
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_955fb2fb37d5.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_find_div_mul_params_O:
  forall nc d p,
    find_div_mul_params O nc d p = None.
Proof.
  reflexivity.
Qed.

End CoqLoad_955fb2fb37d5.
