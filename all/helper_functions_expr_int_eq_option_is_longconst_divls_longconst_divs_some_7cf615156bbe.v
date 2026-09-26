(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divls_const_const
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7cf615156bbe.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divls_const_const:
  forall {hf: helper_functions} e1 e2 n1 n2,
    is_longconst e2 = Some n2 ->
    is_longconst e1 = Some n1 ->
    divls e1 e2 = longconst (Int64.divs n1 n2).
Proof.
  intros.
  unfold divls.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_7cf615156bbe.
