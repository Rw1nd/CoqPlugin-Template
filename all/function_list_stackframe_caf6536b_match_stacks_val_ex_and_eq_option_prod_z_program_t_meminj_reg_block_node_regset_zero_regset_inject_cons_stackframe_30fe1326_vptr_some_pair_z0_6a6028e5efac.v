(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_stacks_inv_cons
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6a6028e5efac.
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
Lemma ug_match_stacks_inv_cons:
  forall j res f sp pc rs s ts bound tbound,
    match_stacks p tp used j (Stackframe res f (Vptr sp Ptrofs.zero) pc rs :: s) ts bound tbound ->
    exists tsp trs ts',
      ts = Stackframe res f (Vptr tsp Ptrofs.zero) pc trs :: ts' /\
      match_stacks p tp used j s ts' sp tsp /\
      j sp = Some (tsp, 0) /\
      regset_inject j rs trs.
Proof.
  intros j res f sp pc rs s ts bound tbound Hm.
  inversion Hm; subst; eauto 10.
Qed.

End PROGRAM_PAIR.
End CoqLoad_6a6028e5efac.
