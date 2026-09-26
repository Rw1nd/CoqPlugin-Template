(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_modlu_nonpower2_nosize_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e85817a3e4a5.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_modlu_nonpower2_nosize_some:
  forall {hf: helper_functions} e1 e2 n2 p m,
    is_longconst e2 = Some n2 ->
    is_longconst e1 = None ->
    Int64.is_power2 n2 = None ->
    optim_for_size tt = false ->
    divlu_mul_params (Int64.unsigned n2) = Some (p, m) ->
    modlu e1 e2 = Elet e1 (modl_from_divl (divlu_mull p m) n2).
Proof.
  intros.
  unfold modlu.
  rewrite H, H0, H1, H2, H3.
  reflexivity.
Qed.

End CoqLoad_e85817a3e4a5.
