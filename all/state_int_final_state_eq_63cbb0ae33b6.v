(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_final_state_determ
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_63cbb0ae33b6.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.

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


(* Extracted target lemma. *)
Lemma ltl_final_state_determ:
  forall st r1 r2,
    final_state st r1 ->
    final_state st r2 ->
    r1 = r2.
Proof.
  intros st r1 r2 H1 H2.
  destruct (ltl_final_state_inv st r1 H1) as (rs1 & m1 & Hst1 & Hres1).
  destruct (ltl_final_state_inv st r2 H2) as (rs2 & m2 & Hst2 & Hres2).
  subst st.
  inversion Hst2; subst.
  assert (Vint r1 = Vint r2) as Hr.
  { rewrite Hres1 in Hres2. exact Hres2. }
  inversion Hr; subst; reflexivity.
Qed.

End CoqLoad_63cbb0ae33b6.
