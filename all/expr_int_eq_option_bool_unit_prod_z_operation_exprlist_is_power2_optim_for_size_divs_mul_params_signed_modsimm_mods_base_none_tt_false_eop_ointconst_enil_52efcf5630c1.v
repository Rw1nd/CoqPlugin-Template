(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_modsimm_nonpower2_nosize_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_52efcf5630c1.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_modsimm_nonpower2_nosize_none:
  forall e1 n2,
    Int.is_power2 n2 = None ->
    optim_for_size tt = false ->
    divs_mul_params (Int.signed n2) = None ->
    modsimm e1 n2 = mods_base e1 (Eop (Ointconst n2) Enil).
Proof.
  intros.
  unfold modsimm.
  rewrite H, H0, H1.
  reflexivity.
Qed.

End CoqLoad_52efcf5630c1.
