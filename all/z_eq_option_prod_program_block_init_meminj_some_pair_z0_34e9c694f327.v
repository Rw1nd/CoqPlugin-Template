(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_init_meminj_some_zero
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34e9c694f327.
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

Lemma ug_init_meminj_inv:
  forall b b' delta,
    init_meminj p tp b = Some (b', delta) ->
    exists id,
      Genv.invert_symbol (Genv.globalenv p) b = Some id /\
      Genv.find_symbol (Genv.globalenv tp) id = Some b' /\
      delta = 0.
Proof.
  intros b b' delta H.
  unfold init_meminj in H.
  destruct (Genv.invert_symbol (Genv.globalenv p) b) as [id |] eqn:Hinv.
  - destruct (Genv.find_symbol (Genv.globalenv tp) id) as [tb |] eqn:Hsym.
    + inversion H; subst.
      exists id.
      repeat split; auto.
    + discriminate.
  - discriminate.
Qed.


(* Extracted target lemma. *)
Lemma ug_init_meminj_some_zero:
  forall b b' delta,
    init_meminj p tp b = Some (b', delta) ->
    delta = 0.
Proof.
  intros b b' delta H.
  destruct (ug_init_meminj_inv b b' delta H) as [id [Hinv [Hsym Hzero]]].
  exact Hzero.
Qed.

End PROGRAM_PAIR.
End CoqLoad_34e9c694f327.
