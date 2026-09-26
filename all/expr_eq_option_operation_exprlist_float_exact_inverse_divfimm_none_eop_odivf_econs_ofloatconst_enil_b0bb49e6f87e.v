(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divfimm_none
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b0bb49e6f87e.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divfimm_none:
  forall e n,
    Float.exact_inverse n = None ->
    divfimm e n = Eop Odivf (e ::: Eop (Ofloatconst n) Enil ::: Enil).
Proof.
  intros.
  unfold divfimm.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_b0bb49e6f87e.
