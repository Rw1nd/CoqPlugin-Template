(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_need_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f50d7f688d0f.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_need_eq :
  forall r nv ne,
    add_need r nv ne = NE.set r (nlub nv (NE.get r ne)) ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_f50d7f688d0f.
