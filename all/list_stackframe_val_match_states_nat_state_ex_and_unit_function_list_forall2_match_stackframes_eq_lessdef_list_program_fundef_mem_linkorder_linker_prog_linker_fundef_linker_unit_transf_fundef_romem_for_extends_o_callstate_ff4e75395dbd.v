(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_states_call_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ff4e75395dbd.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_states_call_inv:
  forall prog s f args m s' tf args' m',
    @match_states prog O (Callstate s f args m)
                         (Callstate s' tf args' m') ->
    exists cu,
      linkorder cu prog /\
      list_forall2 (@match_stackframes prog) s s' /\
      tf = Constprop.transf_fundef (ValueAnalysis.romem_for cu) f /\
      Val.lessdef_list args args' /\
      Mem.extends m m'.
Proof.
  intros prog s f args m s' tf args' m' H.
  inversion H; subst.
  exists cu.
  split.
  - exact LINK.
  - split.
    + exact STACKS.
    + split.
      * reflexivity.
      * split.
        { auto. }
        { auto. }
Qed.

End CoqLoad_ff4e75395dbd.
