(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_stackframes_target
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6ee684574e19.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_stackframes_target:
  forall prog res f sp pc rs tf,
    @match_stackframes prog (Stackframe res f sp pc rs) tf ->
    exists cu rs',
      tf = Stackframe res (Constprop.transf_function (ValueAnalysis.romem_for cu) f) sp pc rs' /\
      linkorder cu prog /\
      regs_lessdef rs rs'.
Proof.
  intros prog res f sp pc rs tf H.
  inversion H as [res0 sp0 pc0 rs0 f0 rs' cu LINK REG]; subst.
  exists cu, rs'.
  split.
  - reflexivity.
  - split; [exact LINK | exact REG].
Qed.

End CoqLoad_6ee684574e19.
