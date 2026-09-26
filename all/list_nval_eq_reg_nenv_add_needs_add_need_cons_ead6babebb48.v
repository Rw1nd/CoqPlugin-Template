(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: add_needs_cons_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ead6babebb48.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma add_needs_cons_cons :
  forall r rs nv nvs ne,
    add_needs (r :: rs) (nv :: nvs) ne = add_need r nv (add_needs rs nvs ne).
Proof.
  reflexivity.
Qed.

End CoqLoad_ead6babebb48.
