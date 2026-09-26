(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_stackframes_push
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d10a800ed7c9.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_stackframes_push:
  forall prog sf tf s s',
    @match_stackframes prog sf tf ->
    list_forall2 (@match_stackframes prog) s s' ->
    list_forall2 (@match_stackframes prog) (sf :: s) (tf :: s').
Proof.
  intros; constructor; auto.
Qed.

End CoqLoad_d10a800ed7c9.
