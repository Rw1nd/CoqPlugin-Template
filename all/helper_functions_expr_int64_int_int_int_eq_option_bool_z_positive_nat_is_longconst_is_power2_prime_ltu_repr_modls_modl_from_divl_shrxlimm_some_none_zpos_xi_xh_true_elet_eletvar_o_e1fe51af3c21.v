(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_modls_power2_small
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e1fe51af3c21.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_modls_power2_small:
  forall {hf: helper_functions} e1 e2 n2 l,
    is_longconst e2 = Some n2 ->
    is_longconst e1 = None ->
    Int64.is_power2' n2 = Some l ->
    Int.ltu l (Int.repr 63) = true ->
    modls e1 e2 =
    Elet e1 (modl_from_divl (shrxlimm (Eletvar O) l) n2).
Proof.
  intros.
  unfold modls.
  rewrite H, H0, H1, H2.
  reflexivity.
Qed.

End CoqLoad_e1fe51af3c21.
