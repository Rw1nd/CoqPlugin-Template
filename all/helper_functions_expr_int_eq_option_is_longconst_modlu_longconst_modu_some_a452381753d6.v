(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_modlu_const_const
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a452381753d6.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_modlu_const_const:
  forall {hf: helper_functions} e1 e2 n1 n2,
    is_longconst e2 = Some n2 ->
    is_longconst e1 = Some n1 ->
    modlu e1 e2 = longconst (Int64.modu n1 n2).
Proof.
  intros.
  unfold modlu.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_a452381753d6.
