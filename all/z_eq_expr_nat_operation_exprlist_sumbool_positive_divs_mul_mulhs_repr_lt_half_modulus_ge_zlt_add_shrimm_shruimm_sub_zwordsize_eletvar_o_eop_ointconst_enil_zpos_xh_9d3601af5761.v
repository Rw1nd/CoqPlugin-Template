(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divs_mul_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d3601af5761.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divs_mul_eq:
  forall p m,
    divs_mul p m =
    let e2 := mulhs (Eletvar O) (Eop (Ointconst (Int.repr m)) Enil) in
    let e3 := if zlt m Int.half_modulus then e2 else add e2 (Eletvar O) in
    add (shrimm e3 (Int.repr p))
        (shruimm (Eletvar O) (Int.repr (Int.zwordsize - 1))).
Proof.
  reflexivity.
Qed.

End CoqLoad_9d3601af5761.
