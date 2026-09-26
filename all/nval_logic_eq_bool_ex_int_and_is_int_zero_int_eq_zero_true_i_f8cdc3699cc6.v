(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: is_int_zero_true_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f8cdc3699cc6.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma is_int_zero_true_inv :
  forall v,
    is_int_zero v = true ->
    exists n, v = I n /\ Int.eq n Int.zero = true.
Proof.
  destruct v; simpl; intros; try discriminate.
  eexists; split; eauto.
Qed.

End CoqLoad_f8cdc3699cc6.
