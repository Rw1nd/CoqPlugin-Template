(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_modls_nonpower2_nosize_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e236e811a88a.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_modls_nonpower2_nosize_none:
  forall {hf: helper_functions} e1 e2 n2,
    is_longconst e2 = Some n2 ->
    is_longconst e1 = None ->
    Int64.is_power2' n2 = None ->
    optim_for_size tt = false ->
    divls_mul_params (Int64.signed n2) = None ->
    modls e1 e2 = modls_base e1 e2.
Proof.
  intros.
  unfold modls.
  rewrite H, H0, H1, H2, H3.
  reflexivity.
Qed.

End CoqLoad_e236e811a88a.
