(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_prog_1_main
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5e224c9e2dda.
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


(* Extracted target lemma. *)
Lemma ug_match_prog_1_main:
  forall u p tp,
    match_prog_1 u p tp ->
    prog_main tp = prog_main p.
Proof.
  intros u p tp Hm.
  destruct Hm as [Hmain Hpublic Hdef Huniq].
  exact Hmain.
Qed.

End MATCH_PROG.
End CoqLoad_5e224c9e2dda.
