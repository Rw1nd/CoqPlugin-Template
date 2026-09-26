(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_vmatch_val_of_aval
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7729e06bc921.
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
Lemma vd_vmatch_val_of_aval :
  forall bc a,
    match a with
    | I _ | L _ | F _ | FS _ => ValueDomain.vmatch bc (val_of_aval a) a
    | _ => True
    end.
Proof.
  destruct a; simpl; constructor.
Qed.

End CoqLoad_7729e06bc921.
