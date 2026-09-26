(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_stackframes_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f2b324a775e4.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.


(* Extracted target lemma. *)
Lemma user_match_stackframes_inv:
  forall prog sf tf,
    @match_stackframes prog sf tf ->
    exists res sp pc rs f rs' cu,
      sf = Stackframe res f sp pc rs /\
      tf = Stackframe res (Constprop.transf_function (ValueAnalysis.romem_for cu) f)
                       sp pc rs' /\
      linkorder cu prog /\
      regs_lessdef rs rs'.
Proof.
  intros prog sf tf H.
  inversion H as [res sp pc rs f rs' cu LINK REG]; subst.
  exists res, sp, pc, rs, f, rs', cu.
  split.
  - reflexivity.
  - split.
    + reflexivity.
    + split.
      * exact LINK.
      * exact REG.
Qed.

End CoqLoad_f2b324a775e4.
