(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Iload_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a3902cae87c6.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Iload_zero :
  forall f dm approx pc chunk addr args dst s ne nm,
    (fn_code f) ! pc = Some (Iload chunk addr args dst s) ->
    is_dead (nreg ne dst) = false ->
    is_int_zero (nreg ne dst) = true ->
    transfer f dm approx pc (ne, nm) = (kill dst ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  simpl.
  rewrite H0.
  rewrite H1.
  reflexivity.
Qed.

End CoqLoad_a3902cae87c6.
