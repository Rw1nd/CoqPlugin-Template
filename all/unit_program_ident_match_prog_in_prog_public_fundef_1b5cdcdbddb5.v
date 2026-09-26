(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_prog_public_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1b5cdcdbddb5.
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

Lemma ug_match_prog_1_public_right:
  forall u p tp id,
    match_prog_1 u p tp ->
    List.In id (prog_public tp) ->
    List.In id (prog_public p).
Proof.
  intros u p tp id Hm HIn.
  destruct Hm as [Hmain Hpublic Hdef Huniq].
  rewrite Hpublic in HIn.
  exact HIn.
Qed.


(* Extracted target lemma. *)
Lemma ug_match_prog_public_right:
  forall p tp id,
    match_prog p tp ->
    List.In id (prog_public tp) ->
    List.In id (prog_public p).
Proof.
  intros p tp id Hm HIn.
  destruct Hm as [u [Hvalid Hm1]].
  eapply ug_match_prog_1_public_right; eauto.
Qed.

End MATCH_PROG.
End CoqLoad_1b5cdcdbddb5.
