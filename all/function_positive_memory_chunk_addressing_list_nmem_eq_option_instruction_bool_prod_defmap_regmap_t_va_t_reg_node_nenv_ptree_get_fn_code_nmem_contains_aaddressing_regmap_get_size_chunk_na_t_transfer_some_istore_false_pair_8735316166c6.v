(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Istore_dead
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8735316166c6.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Istore_dead :
  forall f dm approx pc chunk addr args src s ne nm,
    (fn_code f) ! pc = Some (Istore chunk addr args src s) ->
    nmem_contains nm (aaddressing (approx # pc) addr args) (size_chunk chunk) = false ->
    transfer f dm approx pc (ne, nm) = (ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  simpl.
  rewrite H0.
  reflexivity.
Qed.

End CoqLoad_8735316166c6.
