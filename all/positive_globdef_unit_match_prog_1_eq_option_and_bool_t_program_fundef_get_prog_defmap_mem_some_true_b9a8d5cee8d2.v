(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_prog_1_target_def_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b9a8d5cee8d2.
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
Lemma ug_match_prog_1_target_def_some:
  forall u p tp id gd,
    match_prog_1 u p tp ->
    (prog_defmap tp) ! id = Some gd ->
    (prog_defmap p) ! id = Some gd /\ IS.mem id u = true.
Proof.
  intros u p tp id gd Hm Htgt.
  destruct Hm as [Hmain Hpublic Hdef Huniq].
  rewrite Hdef in Htgt.
  destruct (IS.mem id u) eqn:Hmem.
  - simpl in Htgt.
    split; auto.
  - simpl in Htgt.
    discriminate.
Qed.

End MATCH_PROG.
End CoqLoad_b9a8d5cee8d2.
