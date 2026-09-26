(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_final_state_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7891e45ecec1.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_final_state_inv:
  forall st retcode,
    final_state st retcode ->
    exists rs m,
      st = Returnstate nil rs m /\
      Locmap.getpair (map_rpair R (loc_result signature_main)) rs = Vint retcode.
Proof.
  intros st retcode H.
  inversion H; subst.
  exists rs, m.
  split; auto.
Qed.

End CoqLoad_7891e45ecec1.
