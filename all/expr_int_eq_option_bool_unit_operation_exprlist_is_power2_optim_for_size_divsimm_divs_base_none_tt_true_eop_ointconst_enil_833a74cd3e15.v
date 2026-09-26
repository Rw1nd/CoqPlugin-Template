(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divsimm_nonpower2_size
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_833a74cd3e15.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divsimm_nonpower2_size:
  forall e1 n2,
    Int.is_power2 n2 = None ->
    optim_for_size tt = true ->
    divsimm e1 n2 = divs_base e1 (Eop (Ointconst n2) Enil).
Proof.
  intros.
  unfold divsimm.
  rewrite H, H0.
  reflexivity.
Qed.

End CoqLoad_833a74cd3e15.
