(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divu_mul_params_none_search
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c36bd4462949.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divu_mul_params_none_search:
  forall d,
    find_div_mul_params Int.wordsize
      (Int.modulus - Int.modulus mod d - 1) d 32 = None ->
    divu_mul_params d = None.
Proof.
  intros.
  unfold divu_mul_params.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_c36bd4462949.
