(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divu_const_nonconst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7d43fe7c38b3.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divu_const_nonconst:
  forall e1 e2 n2,
    is_intconst e2 = Some n2 ->
    is_intconst e1 = None ->
    divu e1 e2 = divuimm e1 n2.
Proof.
  intros.
  unfold divu.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_7d43fe7c38b3.
