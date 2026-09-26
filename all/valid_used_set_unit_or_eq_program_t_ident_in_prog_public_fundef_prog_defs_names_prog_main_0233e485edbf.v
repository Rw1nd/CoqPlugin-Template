(* Source: extracted_lemmas-gpt/compcert/compcert_9_backend_Unusedglobproof.v
   Target lemma: ug_valid_used_set_public_defined
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0233e485edbf.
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

Lemma ug_valid_used_set_public:
  forall p u id,
    valid_used_set p u ->
    List.In id (prog_public p) ->
    IS.In id u.
Proof.
  intros p u id Hvalid Hpub.
  destruct Hvalid as [Hclosed Hmain Hpublic Hdefined].
  eauto.
Qed.

Lemma ug_valid_used_set_defined:
  forall p u id,
    valid_used_set p u ->
    IS.In id u ->
    List.In id (prog_defs_names p) \/ id = prog_main p.
Proof.
  intros p u id Hvalid Hin.
  destruct Hvalid as [Hclosed Hmain Hpublic Hdefined].
  eauto.
Qed.


(* Extracted target lemma. *)
Lemma ug_valid_used_set_public_defined:
  forall p u id,
    valid_used_set p u ->
    List.In id (prog_public p) ->
    List.In id (prog_defs_names p) \/ id = prog_main p.
Proof.
  intros p u id Hvalid Hpub.
  apply ug_valid_used_set_defined with (u := u); auto.
  apply ug_valid_used_set_public with (p := p); auto.
Qed.

End VALID_USED_SET.
End CoqLoad_0233e485edbf.
