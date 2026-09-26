(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_prog_target_def_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_65b6f87a334a.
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


(* Extracted target lemma. *)
Lemma ug_match_prog_target_def_some:
  forall p tp id gd,
    match_prog p tp ->
    (prog_defmap tp) ! id = Some gd ->
    exists u,
      valid_used_set p u /\
      match_prog_1 u p tp /\
      (prog_defmap p) ! id = Some gd /\
      IS.mem id u = true.
Proof.
  intros p tp id gd Hm Htgt.
  destruct Hm as [u [Hvalid Hm1]].
  destruct (ug_match_prog_1_target_def_some u p tp id gd Hm1 Htgt) as [Hsrc Hmem].
  exists u.
  split; [ exact Hvalid
         | split; [ exact Hm1
                   | split; [ exact Hsrc | exact Hmem ] ] ].
Qed.

End MATCH_PROG.
End CoqLoad_65b6f87a334a.
