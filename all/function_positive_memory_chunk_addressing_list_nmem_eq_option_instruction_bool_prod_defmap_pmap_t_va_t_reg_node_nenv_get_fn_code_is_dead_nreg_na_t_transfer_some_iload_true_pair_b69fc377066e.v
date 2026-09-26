(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Iload_dead
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b69fc377066e.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Iload_dead :
  forall f dm approx pc chunk addr args dst s ne nm,
    (fn_code f) ! pc = Some (Iload chunk addr args dst s) ->
    is_dead (nreg ne dst) = true ->
    transfer f dm approx pc (ne, nm) = (ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  simpl.
  rewrite H0.
  reflexivity.
Qed.

End CoqLoad_b69fc377066e.
