(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divfs_singleconst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bfca5774b2af.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divfs_singleconst:
  forall e1 n2,
    divfs e1 (Eop (Osingleconst n2) Enil) = divfsimm e1 n2.
Proof.
  intros.
  unfold divfs, divfs_match.
  reflexivity.
Qed.

End CoqLoad_bfca5774b2af.
