(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: kill_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9076aca12a26.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma kill_eq :
  forall r ne,
    kill r ne = NE.set r Nothing ne.
Proof.
  reflexivity.
Qed.

End CoqLoad_9076aca12a26.
