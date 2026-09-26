(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divu_mul_params_none_guard
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_44228819e5fb.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divu_mul_params_none_guard:
  forall d p0 p m,
    find_div_mul_params Int.wordsize
      (Int.modulus - Int.modulus mod d - 1) d 32 = Some (p0, m) ->
    p = p0 - 32 ->
    (zlt 0 d &&
     zle (two_p (32 + p)) (m * d) &&
     zle (m * d) (two_p (32 + p) + two_p p) &&
     zle 0 m &&
     zlt m Int.modulus &&
     zle 0 p &&
     zlt p 32) = false ->
    divu_mul_params d = None.
Proof.
  intros d p0 p m Hfind Hp Hcond.
  subst p.
  unfold divu_mul_params.
  rewrite Hfind.
  cbv beta iota.
  cbv beta iota in Hcond.
  rewrite Hcond.
  reflexivity.
Qed.

End CoqLoad_44228819e5fb.
