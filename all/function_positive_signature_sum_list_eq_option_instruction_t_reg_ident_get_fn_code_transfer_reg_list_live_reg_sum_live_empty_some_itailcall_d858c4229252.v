(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_itailcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d858c4229252.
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
Lemma derived_transfer_itailcall:
  forall f pc after sg ros args,
    ((f.(fn_code)) ! pc) = Some (Itailcall sg ros args) ->
    transfer f pc after =
      reg_list_live args (reg_sum_live ros Regset.empty).
Proof.
  intros f pc after sg ros args H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_d858c4229252.
