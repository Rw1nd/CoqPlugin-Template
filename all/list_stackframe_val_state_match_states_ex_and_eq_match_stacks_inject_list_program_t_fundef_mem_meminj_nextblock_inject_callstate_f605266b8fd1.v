(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_states_call_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f605266b8fd1.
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
Lemma ug_match_states_call_inv:
  forall s fd args m st2,
    match_states p tp used (Callstate s fd args m) st2 ->
    exists ts targs tm j,
      st2 = Callstate ts fd targs tm /\
      match_stacks p tp used j s ts (Mem.nextblock m) (Mem.nextblock tm) /\
      Val.inject_list j args targs /\
      Mem.inject j m tm.
Proof.
  intros s fd args m st2 Hm.
  inversion Hm; subst; eauto 10.
Qed.

End PROGRAM_PAIR.
End CoqLoad_f605266b8fd1.
