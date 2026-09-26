(* Source: extracted_lemmas-gpt/compcert/compcert_23_backend_Bounds.v
   Target lemma: slots_of_instr_builtin_arg_complete_user
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f30a38d0dc01.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Ordered.

From compcert Require Import Intv.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Machregs Locations.

From compcert Require Import Linear.

From compcert Require Import Conventions.

From compcert.backend Require Import Bounds.

Require Import Coq.Lists.List.

From Stdlib.Sorting Require Import SetoidList.

Require Import Coq.ZArith.ZArith.

Local Open Scope Z_scope.

Local Open Scope list_scope.

Lemma slots_of_locs_complete_user:
  forall l sl ofs ty,
    In (S sl ofs ty) l ->
    In (sl, ofs, ty) (slots_of_locs l).
Proof.
  induction l as [| a l IH]; simpl; intros sl ofs ty H.
  - contradiction.
  - destruct a as [r | sl0 ofs0 ty0].
    + apply IH.
      destruct H as [Heq | Hin].
      * inversion Heq.
      * exact Hin.
    + destruct H as [H | H].
      * inversion H; subst.
        simpl.
        left; reflexivity.
      * simpl.
        right.
        apply IH; exact H.
Qed.


(* Extracted target lemma. *)
Lemma slots_of_instr_builtin_arg_complete_user:
  forall ef args res sl ofs ty,
    In (S sl ofs ty) (params_of_builtin_args args) ->
    In (sl, ofs, ty) (slots_of_instr (Lbuiltin ef args res)).
Proof.
  intros ef args res sl ofs ty H.
  simpl.
  apply slots_of_locs_complete_user.
  exact H.
Qed.

End CoqLoad_f30a38d0dc01.
