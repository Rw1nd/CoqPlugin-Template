(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Icall_known_dead
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d80b7cef5473.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Icall_known_dead :
  forall f dm approx pc sig ros args res s ne nm bf,
    (fn_code f) ! pc = Some (Icall sig ros args res s) ->
    is_known_runtime_function dm ros = Some bf ->
    is_dead (nreg ne res) = true ->
    transfer f dm approx pc (ne, nm) = (ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  simpl.
  rewrite H0.
  rewrite H1.
  reflexivity.
Qed.

End CoqLoad_d80b7cef5473.
