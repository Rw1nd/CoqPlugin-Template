(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_aval_of_val_val_of_aval
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ccaa776b50d0.
From Coq Require Import FunInd Zwf.

From compcert Require Import Coqlib Maps Zbits Integers Floats Lattice.

From compcert Require Import Compopts AST.

From compcert Require Import Values Memory Globalenvs Builtins Events.

From compcert Require Import Registers RTL.

From compcert Require Import Conventions1.

Require Import Lia.

From compcert Require Import ValueDomain.

Import AVal.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma vd_aval_of_val_val_of_aval :
  forall a,
    aval_of_val (val_of_aval a) =
    match a with
    | I i => Some (I i)
    | L i => Some (L i)
    | F f => Some (F f)
    | FS f => Some (FS f)
    | _ => None
    end.
Proof.
  destruct a; reflexivity.
Qed.

End CoqLoad_ccaa776b50d0.
