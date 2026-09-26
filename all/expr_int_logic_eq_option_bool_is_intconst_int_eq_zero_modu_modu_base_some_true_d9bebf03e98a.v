(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_modu_const_const_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d9bebf03e98a.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_modu_const_const_zero:
  forall e1 e2 n1 n2,
    is_intconst e2 = Some n2 ->
    is_intconst e1 = Some n1 ->
    Int.eq n2 Int.zero = true ->
    modu e1 e2 = modu_base e1 e2.
Proof.
  intros.
  unfold modu.
  rewrite H, H0, H1.
  reflexivity.
Qed.

End CoqLoad_d9bebf03e98a.
