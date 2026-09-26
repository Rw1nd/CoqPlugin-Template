(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divsimm_power2_small
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8c08239c4470.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divsimm_power2_small:
  forall e1 n2 l,
    Int.is_power2 n2 = Some l ->
    Int.ltu l (Int.repr 31) = true ->
    divsimm e1 n2 = shrximm e1 l.
Proof.
  intros.
  unfold divsimm.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_8c08239c4470.
