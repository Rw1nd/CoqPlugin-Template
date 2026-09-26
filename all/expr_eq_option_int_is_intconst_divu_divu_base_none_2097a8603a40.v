(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divu_nonconst_divisor
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2097a8603a40.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divu_nonconst_divisor:
  forall e1 e2,
    is_intconst e2 = None ->
    divu e1 e2 = divu_base e1 e2.
Proof.
  intros.
  unfold divu.
  rewrite H.
  destruct (is_intconst e1).
  reflexivity.
  reflexivity.
Qed.

End CoqLoad_2097a8603a40.
