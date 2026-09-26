(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Ljumptable_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f069422dab1f.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Ljumptable_inv:
  forall ge s f sp arg tbl bb rs m t st,
    step ge (Block s f sp (Ljumptable arg tbl :: bb) rs m) t st ->
    exists n pc rs1,
      rs (R arg) = Vint n /\
      list_nth_z tbl (Int.unsigned n) = Some pc /\
      rs1 = undef_regs destroyed_by_jumptable rs /\
      t = E0 /\
      st = State s f sp pc rs1 m.
Proof.
  intros ge s f sp arg tbl bb rs m t st H.
  inversion H; subst; try discriminate.
  eexists; eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_f069422dab1f.
