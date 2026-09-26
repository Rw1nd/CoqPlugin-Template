(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_workset_incl_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ab6530c404eb.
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
Lemma ug_workset_incl_refl:
  forall w,
    workset_incl w w.
Proof.
  intro w.
  constructor.
  - intros id Hin. exact Hin.
  - intros id Hin. exact Hin.
  - intros id Hin. left. exact Hin.
Qed.

End CoqLoad_ab6530c404eb.
