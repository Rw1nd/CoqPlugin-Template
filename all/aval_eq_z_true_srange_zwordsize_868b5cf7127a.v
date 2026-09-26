(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_srange_default
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_868b5cf7127a.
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
Lemma vd_srange_default :
  forall v,
    match v with
    | I _ | IU _ | Uns _ _ | Sgn _ _ => True
    | _ => srange v = Int.zwordsize
    end.
Proof.
  destruct v; simpl; try constructor; reflexivity.
Qed.

End CoqLoad_868b5cf7127a.
