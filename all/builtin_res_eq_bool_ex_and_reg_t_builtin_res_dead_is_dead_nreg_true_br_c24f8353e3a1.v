(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: builtin_res_dead_true_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c24f8353e3a1.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma builtin_res_dead_true_inv :
  forall res ne,
    builtin_res_dead res ne = true ->
    exists r, res = BR r /\ is_dead (nreg ne r) = true.
Proof.
  destruct res; simpl; intros; try discriminate.
  eexists; split; eauto.
Qed.

End CoqLoad_c24f8353e3a1.
