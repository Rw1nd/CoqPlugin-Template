(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_find_div_mul_params_S_false
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_29951f6e3ddf.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_find_div_mul_params_S_false:
  forall fuel nc d p,
    proj_sumbool (zlt (nc * (d - two_p p mod d)) (two_p p)) = false ->
    find_div_mul_params (S fuel) nc d p =
    find_div_mul_params fuel nc d (p + 1).
Proof.
  intros.
  simpl.
  set (twp := two_p p) in *.
  destruct (zlt (nc * (d - twp mod d)) twp) as [Hlt | Hge].
  - simpl in H.
    discriminate H.
  - reflexivity.
Qed.

End CoqLoad_29951f6e3ddf.
