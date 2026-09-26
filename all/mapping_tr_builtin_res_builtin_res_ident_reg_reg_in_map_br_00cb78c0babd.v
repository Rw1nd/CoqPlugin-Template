(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: tr_builtin_res_var_reg_in_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_00cb78c0babd.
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


(* Extracted target lemma. *)
Lemma tr_builtin_res_var_reg_in_map :
  forall map id r,
    tr_builtin_res map (BR id) (BR r) ->
    reg_in_map map r.
Proof.
  intros map id r H.
  inversion H; subst.
  eapply reg_in_map_var with (id := id).
  eauto.
Qed.

End CoqLoad_00cb78c0babd.
