(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Iop_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_67e069e1d88d.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Iop_zero :
  forall f dm approx pc op args res s ne nm,
    (fn_code f) ! pc = Some (Iop op args res s) ->
    is_dead (nreg ne res) = false ->
    is_int_zero (nreg ne res) = true ->
    transfer f dm approx pc (ne, nm) = (kill res ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  simpl.
  rewrite H0.
  rewrite H1.
  reflexivity.
Qed.

End CoqLoad_67e069e1d88d.
