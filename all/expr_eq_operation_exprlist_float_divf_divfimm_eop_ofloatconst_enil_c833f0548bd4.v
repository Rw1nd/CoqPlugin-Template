(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divf_floatconst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c833f0548bd4.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divf_floatconst:
  forall e1 n2,
    divf e1 (Eop (Ofloatconst n2) Enil) = divfimm e1 n2.
Proof.
  intros.
  unfold divf, divf_match.
  reflexivity.
Qed.

End CoqLoad_c833f0548bd4.
