(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Iop_dead
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9a5999243ae0.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Iop_dead :
  forall f dm approx pc op args res s ne nm,
    (fn_code f) ! pc = Some (Iop op args res s) ->
    is_dead (nreg ne res) = true ->
    transfer f dm approx pc (ne, nm) = (ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  simpl.
  rewrite H0.
  reflexivity.
Qed.

End CoqLoad_9a5999243ae0.
