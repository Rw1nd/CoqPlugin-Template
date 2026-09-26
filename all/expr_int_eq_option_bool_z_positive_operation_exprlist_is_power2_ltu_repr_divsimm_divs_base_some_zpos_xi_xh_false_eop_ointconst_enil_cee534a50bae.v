(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divsimm_power2_large
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cee534a50bae.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divsimm_power2_large:
  forall e1 n2 l,
    Int.is_power2 n2 = Some l ->
    Int.ltu l (Int.repr 31) = false ->
    divsimm e1 n2 = divs_base e1 (Eop (Ointconst n2) Enil).
Proof.
  intros.
  unfold divsimm.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_cee534a50bae.
