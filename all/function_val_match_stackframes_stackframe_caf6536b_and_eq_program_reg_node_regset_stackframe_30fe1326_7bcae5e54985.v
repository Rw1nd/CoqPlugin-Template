(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_stackframes_components
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7bcae5e54985.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_stackframes_components:
  forall prog res f sp pc rs res' tf sp' pc' rs',
    @match_stackframes prog (Stackframe res f sp pc rs)
                            (Stackframe res' tf sp' pc' rs') ->
    res = res' /\ sp = sp' /\ pc = pc'.
Proof.
  intros prog res f sp pc rs res' tf sp' pc' rs' H.
  inversion H; subst; auto.
Qed.

End CoqLoad_7bcae5e54985.
