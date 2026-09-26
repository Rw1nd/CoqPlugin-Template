(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_ibuiltin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a1779d74f6b3.
From compcert Require Import Coqlib.

From compcert Require Import Maps.

From compcert Require Import Lattice.

From compcert Require Import AST.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import RTL.

From compcert Require Import Kildall.

From compcert Require Import Liveness.


(* Extracted target lemma. *)
Lemma derived_transfer_ibuiltin:
  forall f pc after ef args res s,
    ((f.(fn_code)) ! pc) = Some (Ibuiltin ef args res s) ->
    transfer f pc after =
      reg_list_live (params_of_builtin_args args)
        (reg_list_dead (params_of_builtin_res res) after).
Proof.
  intros f pc after ef args res s H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_a1779d74f6b3.
