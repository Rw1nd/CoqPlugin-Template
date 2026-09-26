(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_ros_need_all_inl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8323d99d8a49.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_ros_need_all_inl :
  forall r ne,
    add_ros_need_all (inl r) ne = add_need_all r ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_8323d99d8a49.
