(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divuimm_power2
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1bb4df0aa517.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divuimm_power2:
  forall e1 n2 l,
    Int.is_power2 n2 = Some l ->
    divuimm e1 n2 = shruimm e1 l.
Proof.
  intros.
  unfold divuimm.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_1bb4df0aa517.
