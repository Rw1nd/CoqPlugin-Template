(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Ibuiltin
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_49393b98a1e4.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Ibuiltin :
  forall f dm approx pc ef args res s ne nm,
    (fn_code f) ! pc = Some (Ibuiltin ef args res s) ->
    transfer f dm approx pc (ne, nm) =
    transfer_builtin (approx # pc) ef args res ne nm.
Proof.
  intros.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_49393b98a1e4.
