(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Icall_unknown
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d25b01c42862.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Icall_unknown :
  forall dm approx an pc sig ros args res s,
    is_known_runtime_function dm ros = None ->
    transf_instr dm approx an pc (Icall sig ros args res s) =
    Icall sig ros args res s.
Proof.
  intros.
  unfold transf_instr; simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_d25b01c42862.
