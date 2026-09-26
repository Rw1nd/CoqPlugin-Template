(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lstore_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b7799f09c1ec.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lstore_inv:
  forall ge s f sp chunk addr args src bb rs m t st,
    step ge (Block s f sp (Lstore chunk addr args src :: bb) rs m) t st ->
    exists a rs1 m1,
      eval_addressing ge sp addr (reglist rs args) = Some a /\
      Mem.storev chunk m a (rs (R src)) = Some m1 /\
      rs1 = undef_regs (destroyed_by_store chunk addr) rs /\
      t = E0 /\
      st = Block s f sp bb rs1 m1.
Proof.
  intros ge s f sp chunk addr args src bb rs m t st H.
  inversion H; subst; try discriminate.
  eexists; eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_b7799f09c1ec.
