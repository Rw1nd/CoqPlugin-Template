(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_divu_mul_params_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0c003cf833cc.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_divu_mul_params_some:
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
     zlt p 32) = true ->
    divu_mul_params d = Some (p, m).
Proof.
  intros.
  subst p.
  unfold divu_mul_params.
  rewrite H.
  cbv beta iota.
  cbv beta iota in H1.
  rewrite H1.
  reflexivity.
Qed.

End CoqLoad_0c003cf833cc.
