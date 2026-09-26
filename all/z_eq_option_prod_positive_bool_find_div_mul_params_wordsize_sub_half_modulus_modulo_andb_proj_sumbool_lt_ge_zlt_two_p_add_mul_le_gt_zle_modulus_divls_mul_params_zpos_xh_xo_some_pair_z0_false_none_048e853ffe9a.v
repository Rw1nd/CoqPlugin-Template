(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divls_mul_params_none_guard
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_048e853ffe9a.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divls_mul_params_none_guard:
  forall d p0 p m,
    find_div_mul_params Int64.wordsize
      (Int64.half_modulus - Int64.half_modulus mod d - 1) d 64 = Some (p0, m) ->
    p = p0 - 64 ->
    (zlt 0 d &&
     zlt (two_p (64 + p)) (m * d) &&
     zle (m * d) (two_p (64 + p) + two_p (p + 1)) &&
     zle 0 m &&
     zlt m Int64.modulus &&
     zle 0 p &&
     zlt p 64) = false ->
    divls_mul_params d = None.
Proof.
  intros.
  subst p.
  unfold divls_mul_params.
  rewrite H.
  cbv beta iota.
  cbv beta iota in H1.
  rewrite H1.
  reflexivity.
Qed.

End CoqLoad_048e853ffe9a.
