(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_match_prog_1_public_right
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_48cab5ce8a5a.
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

End MATCH_PROG.
End CoqLoad_48cab5ce8a5a.
