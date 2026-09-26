(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divu_mul_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b7226855c2fc.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divu_mul_eq:
  forall p m,
    divu_mul p m =
    shruimm
      (mulhu (Eletvar O) (Eop (Ointconst (Int.repr m)) Enil))
      (Int.repr p).
Proof.
  reflexivity.
Qed.

End CoqLoad_b7226855c2fc.
