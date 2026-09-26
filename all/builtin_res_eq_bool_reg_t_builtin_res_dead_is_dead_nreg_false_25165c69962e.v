(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: builtin_res_dead_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_25165c69962e.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma builtin_res_dead_eq :
  forall res ne,
    builtin_res_dead res ne =
    match res with
    | BR r => is_dead (nreg ne r)
    | _ => false
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_25165c69962e.
