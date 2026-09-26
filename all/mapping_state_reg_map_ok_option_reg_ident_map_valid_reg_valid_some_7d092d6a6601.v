(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: reg_map_ok_some_valid
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7d092d6a6601.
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

Lemma reg_map_ok_some_inv :
  forall map rd id,
    reg_map_ok map rd (Some id) ->
    map.(map_vars) ! id = Some rd.
Proof.
  intros map rd id H.
  inversion H; subst; auto.
Qed.


(* Extracted target lemma. *)
Lemma reg_map_ok_some_valid :
  forall map s rd id,
    map_valid map s ->
    reg_map_ok map rd (Some id) ->
    reg_valid rd s.
Proof.
  intros map s rd id Hvalid Hok.
  eapply map_valid_var; eauto.
  apply reg_map_ok_some_inv in Hok.
  exact Hok.
Qed.

End CoqLoad_7d092d6a6601.
