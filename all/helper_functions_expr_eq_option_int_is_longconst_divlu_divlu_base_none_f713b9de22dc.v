(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divlu_nonconst_divisor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f713b9de22dc.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divlu_nonconst_divisor:
  forall {hf: helper_functions} e1 e2,
    is_longconst e2 = None ->
    divlu e1 e2 = divlu_base e1 e2.
Proof.
  intros.
  unfold divlu.
  rewrite H.
  destruct (is_longconst e1).
  reflexivity.
  reflexivity.
Qed.

End CoqLoad_f713b9de22dc.
