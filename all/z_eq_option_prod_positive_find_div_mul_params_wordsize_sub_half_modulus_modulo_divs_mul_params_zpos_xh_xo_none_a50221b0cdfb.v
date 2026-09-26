(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divs_mul_params_none_search
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a50221b0cdfb.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divs_mul_params_none_search:
  forall d,
    find_div_mul_params Int.wordsize
      (Int.half_modulus - Int.half_modulus mod d - 1) d 32 = None ->
    divs_mul_params d = None.
Proof.
  intros.
  unfold divs_mul_params.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_a50221b0cdfb.
