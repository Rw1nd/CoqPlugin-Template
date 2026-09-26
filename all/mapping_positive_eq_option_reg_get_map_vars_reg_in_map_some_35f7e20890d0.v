(* Source: extracted_lemmas-gpt/compcert/compcert_33_backend_RTLgenspec.v
   Target lemma: reg_in_map_var
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35f7e20890d0.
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


(* Extracted target lemma. *)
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

End CoqLoad_35f7e20890d0.
