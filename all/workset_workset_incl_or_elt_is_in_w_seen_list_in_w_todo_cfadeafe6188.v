(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_workset_incl_track
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cfadeafe6188.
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


(* Extracted target lemma. *)
Lemma ug_workset_incl_track:
  forall w1 w2 id,
    workset_incl w1 w2 ->
    IS.In id w2.(w_seen) ->
    IS.In id w1.(w_seen) \/ List.In id w2.(w_todo).
Proof.
  intros w1 w2 id H Incl.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_cfadeafe6188.
