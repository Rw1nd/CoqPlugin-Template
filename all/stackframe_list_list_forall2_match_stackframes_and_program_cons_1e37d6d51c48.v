(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_stackframes_pop
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1e37d6d51c48.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_stackframes_pop:
  forall prog sf tf s s',
    list_forall2 (@match_stackframes prog) (sf :: s) (tf :: s') ->
    @match_stackframes prog sf tf /\ list_forall2 (@match_stackframes prog) s s'.
Proof.
  intros prog sf tf s s' H.
  inversion H; subst; auto.
Qed.

End CoqLoad_1e37d6d51c48.
