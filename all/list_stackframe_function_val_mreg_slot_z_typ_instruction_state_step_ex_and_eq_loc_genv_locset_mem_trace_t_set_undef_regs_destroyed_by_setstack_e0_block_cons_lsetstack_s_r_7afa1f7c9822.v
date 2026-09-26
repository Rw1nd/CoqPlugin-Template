(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lsetstack_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7afa1f7c9822.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lsetstack_inv:
  forall ge s f sp src sl ofs ty bb rs m t st,
    step ge (Block s f sp (Lsetstack src sl ofs ty :: bb) rs m) t st ->
    exists rs1,
      rs1 =
      Locmap.set (S sl ofs ty) (rs (R src))
        (undef_regs (destroyed_by_setstack ty) rs) /\
      t = E0 /\
      st = Block s f sp bb rs1 m.
Proof.
  intros ge s f sp src sl ofs ty bb rs m t st H.
  inversion H; subst; try discriminate.
  eexists.
  repeat split; eauto.
Qed.

End CoqLoad_7afa1f7c9822.
