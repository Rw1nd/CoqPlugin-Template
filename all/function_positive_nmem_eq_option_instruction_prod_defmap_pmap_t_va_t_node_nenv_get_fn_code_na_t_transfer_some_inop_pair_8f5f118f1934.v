(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Inop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8f5f118f1934.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Inop :
  forall f dm approx pc s ne nm,
    (fn_code f) ! pc = Some (Inop s) ->
    transfer f dm approx pc (ne, nm) = (ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_8f5f118f1934.
