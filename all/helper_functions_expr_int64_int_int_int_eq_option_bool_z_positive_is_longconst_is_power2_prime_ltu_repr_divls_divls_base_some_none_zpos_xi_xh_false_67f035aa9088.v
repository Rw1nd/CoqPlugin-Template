(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divls_power2_large
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67f035aa9088.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divls_power2_large:
  forall {hf: helper_functions} e1 e2 n2 l,
    is_longconst e2 = Some n2 ->
    is_longconst e1 = None ->
    Int64.is_power2' n2 = Some l ->
    Int.ltu l (Int.repr 63) = false ->
    divls e1 e2 = divls_base e1 e2.
Proof.
  intros.
  unfold divls.
  rewrite H, H0, H1, H2.
  reflexivity.
Qed.

End CoqLoad_67f035aa9088.
