(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_used_set_closed_elim
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a51f4ac2dc2b.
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


(* Extracted target lemma. *)
Lemma ug_used_set_closed_elim:
  forall u id gd id',
    used_set_closed p u ->
    IS.In id u ->
    (prog_defmap p) ! id = Some gd ->
    ref_def gd id' ->
    IS.In id' u.
Proof.
  intros u id gd id' Hclosed Hin Hmap Href.
  eauto.
Qed.

End USED_SET_CLOSED.
End CoqLoad_a51f4ac2dc2b.
