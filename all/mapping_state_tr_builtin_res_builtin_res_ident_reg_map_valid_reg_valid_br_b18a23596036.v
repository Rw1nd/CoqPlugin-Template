(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_builtin_res_var_valid
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b18a23596036.
From compcert Require Import Coqlib.

From compcert Require Import Errors.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Switch.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import CminorSel.

From compcert Require Import RTL.

From compcert Require Import RTLgenspec.

From compcert Require Import RTLgen.

Fixpoint exprlist_length (el: exprlist) : nat :=
  match el with
  | Enil => O
  | Econs _ tl => S (exprlist_length tl)
  end.

Lemma reg_in_map_var :
  forall m id r,
    m.(map_vars) ! id = Some r ->
    reg_in_map m r.
Proof.
  intros m id r H.
  unfold reg_in_map.
  left.
  exists id.
  exact H.
Qed.

Lemma map_valid_var :
  forall m s id r,
    map_valid m s ->
    m.(map_vars) ! id = Some r ->
    reg_valid r s.
Proof.
  intros m s id r Hvalid Hget.
  apply Hvalid.
  apply reg_in_map_var with (id := id).
  exact Hget.
Qed.


(* Extracted target lemma. *)
Lemma tr_builtin_res_var_valid :
  forall map s id r,
    map_valid map s ->
    tr_builtin_res map (BR id) (BR r) ->
    reg_valid r s.
Proof.
  intros map s id r Hvalid Htr.
  inversion Htr; subst.
  eapply map_valid_var; eauto.
Qed.

End CoqLoad_b18a23596036.
