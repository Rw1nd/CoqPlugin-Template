(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_states_regular_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7bd248c1d980.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Integers Values Memory Globalenvs Events Smallstep.

From compcert Require Import Op Registers RTL.

From compcert Require Import Unusedglob.

From compcert Require Import Unusedglobproof.

Definition add_def (m: prog_map) (idg: ident * globdef fundef unit) : prog_map :=
  PTree.set (fst idg) (snd idg) m.

Section VALID_USED_SET.

End VALID_USED_SET.

Section USED_SET_CLOSED.

Variable p: program.

End USED_SET_CLOSED.

Section REFS.

End REFS.

Section WORKSET.

Variable p: program.

End WORKSET.

Section MATCH_PROG.

End MATCH_PROG.

Section PROGRAM_PAIR.

Variables p tp: program.

Variable used: IS.t.


(* Extracted target lemma. *)
Lemma ug_match_states_regular_inv:
  forall s f sp pc rs m st2,
    match_states p tp used (State s f (Vptr sp Ptrofs.zero) pc rs m) st2 ->
    exists ts tsp trs tm j,
      st2 = State ts f (Vptr tsp Ptrofs.zero) pc trs tm /\
      match_stacks p tp used j s ts sp tsp /\
      j sp = Some (tsp, 0) /\
      regset_inject j rs trs /\
      Mem.inject j m tm.
Proof.
  intros s f sp pc rs m st2 Hm.
  inversion Hm; subst; eauto 10.
Qed.

End PROGRAM_PAIR.
End CoqLoad_7bd248c1d980.
