(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_find_div_mul_params_S_true
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cd5cb80ae62b.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_find_div_mul_params_S_true:
  forall fuel nc d p,
    proj_sumbool (zlt (nc * (d - two_p p mod d)) (two_p p)) = true ->
    find_div_mul_params (S fuel) nc d p =
    Some (p, (two_p p + d - two_p p mod d) / d).
Proof.
  intros.
  simpl.
  set (twp := two_p p) in *.
  destruct (zlt (nc * (d - twp mod d)) twp) as [Hlt | Hge].
  - reflexivity.
  - simpl in H.
    discriminate H.
Qed.

End CoqLoad_cd5cb80ae62b.
