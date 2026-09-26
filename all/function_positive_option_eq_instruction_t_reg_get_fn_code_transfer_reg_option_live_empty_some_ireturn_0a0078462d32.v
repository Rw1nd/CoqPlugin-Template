(* Source: extracted_lemmas-gpt/compcert/compcert_28_backend_Liveness.v
   Target lemma: derived_transfer_ireturn
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0a0078462d32.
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
Lemma derived_transfer_ireturn:
  forall f pc after optarg,
    ((f.(fn_code)) ! pc) = Some (Ireturn optarg) ->
    transfer f pc after = reg_option_live optarg Regset.empty.
Proof.
  intros f pc after optarg H.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_0a0078462d32.
