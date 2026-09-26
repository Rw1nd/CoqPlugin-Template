(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divls_mull_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_571aef8a7e61.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divls_mull_eq:
  forall {hf: helper_functions} p m,
    divls_mull p m =
    let e2 := mullhs (Eletvar O) (Int64.repr m) in
    let e3 := if zlt m Int64.half_modulus then e2 else addl e2 (Eletvar O) in
    addl (shrlimm e3 (Int.repr p))
         (shrluimm (Eletvar O) (Int.repr (Int64.zwordsize - 1))).
Proof.
  reflexivity.
Qed.

End CoqLoad_571aef8a7e61.
