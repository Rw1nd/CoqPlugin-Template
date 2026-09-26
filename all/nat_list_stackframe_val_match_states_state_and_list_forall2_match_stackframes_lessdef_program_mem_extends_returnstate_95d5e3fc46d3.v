(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_return_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_95d5e3fc46d3.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_return_inv:
  forall prog n s v m s' v' m',
    @match_states prog n (Returnstate s v m)
                         (Returnstate s' v' m') ->
    list_forall2 (@match_stackframes prog) s s' /\
    Val.lessdef v v' /\
    Mem.extends m m'.
Proof.
  intros prog n s v m s' v' m' H.
  inversion H; subst.
  split; auto.
Qed.

End CoqLoad_95d5e3fc46d3.
