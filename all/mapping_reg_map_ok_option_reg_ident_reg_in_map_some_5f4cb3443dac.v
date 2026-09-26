(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: reg_map_ok_some_in_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5f4cb3443dac.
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

Lemma reg_map_ok_some_inv :
  forall map rd id,
    reg_map_ok map rd (Some id) ->
    map.(map_vars) ! id = Some rd.
Proof.
  intros map rd id H.
  inversion H; subst; auto.
Qed.


(* Extracted target lemma. *)
Lemma reg_map_ok_some_in_map :
  forall map rd id,
    reg_map_ok map rd (Some id) ->
    reg_in_map map rd.
Proof.
  intros map rd id H.
  apply reg_in_map_var with (id := id).
  apply reg_map_ok_some_inv in H.
  exact H.
Qed.

End CoqLoad_5f4cb3443dac.
