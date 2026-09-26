(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divlu_mull_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_69cd21dd37df.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divlu_mull_eq:
  forall {hf: helper_functions} p m,
    divlu_mull p m =
    shrluimm (mullhu (Eletvar O) (Int64.repr m)) (Int.repr p).
Proof.
  reflexivity.
Qed.

End CoqLoad_69cd21dd37df.
