(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: kill_builtin_res_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3fdd352da258.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma kill_builtin_res_eq :
  forall res ne,
    kill_builtin_res res ne =
    match res with
    | BR r => kill r ne
    | _ => ne
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_3fdd352da258.
