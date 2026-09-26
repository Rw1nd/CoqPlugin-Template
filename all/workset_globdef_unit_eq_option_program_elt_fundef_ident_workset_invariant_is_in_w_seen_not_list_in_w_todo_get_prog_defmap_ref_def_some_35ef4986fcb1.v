(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_workset_invariant_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_35ef4986fcb1.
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


(* Extracted target lemma. *)
Lemma ug_workset_invariant_elim:
  forall w id gd id',
    workset_invariant p w ->
    IS.In id w ->
    ~ List.In id (w_todo w) ->
    (prog_defmap p) ! id = Some gd ->
    ref_def gd id' ->
    IS.In id' w.
Proof.
  intros w id gd id' Hinv Hin Hnotin Hmap Href.
  eapply Hinv; eauto.
Qed.

End WORKSET.
End CoqLoad_35ef4986fcb1.
