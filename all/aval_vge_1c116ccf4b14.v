(* Source: extracted_lemmas-gpt/compcert/compcert_44_backend_ValueDomain.v
   Target lemma: vd_vge_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1c116ccf4b14.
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
Lemma vd_vge_refl :
  forall v, vge v v.
Proof.
  intros v.
  destruct v as [|i|i|p n|p n|i|f|f|p|p|p].
  - apply vge_bot.
  - apply vge_i.
  - apply vge_iu.
  - apply vge_uns_uns; [lia|constructor].
  - apply vge_sgn_sgn; [lia|constructor].
  - apply vge_l.
  - apply vge_f.
  - apply vge_s.
  - apply vge_num_num. constructor.
  - apply vge_p_p. constructor.
  - apply vge_ip_ip. constructor.
Qed.

End CoqLoad_1c116ccf4b14.
