(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divuimm_nonpower2_nosize_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_57bded516ff3.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divuimm_nonpower2_nosize_some:
  forall e1 n2 p m,
    Int.is_power2 n2 = None ->
    optim_for_size tt = false ->
    divu_mul_params (Int.unsigned n2) = Some (p, m) ->
    divuimm e1 n2 = Elet e1 (divu_mul p m).
Proof.
  intros.
  unfold divuimm.
  rewrite H, H0, H1.
  reflexivity.
Qed.

End CoqLoad_57bded516ff3.
