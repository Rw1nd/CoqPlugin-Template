(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_initial_state_determ
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b673094a205.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.

Lemma ltl_initial_state_inv:
  forall p st,
    initial_state p st ->
    exists b f m0,
      Genv.init_mem p = Some m0 /\
      Genv.find_symbol (Genv.globalenv p) (prog_main p) = Some b /\
      Genv.find_funct_ptr (Genv.globalenv p) b = Some f /\
      funsig f = signature_main /\
      st = Callstate nil f (Locmap.init Vundef) m0.
Proof.
  intros p st H.
  inversion H; subst.
  exists b, f, m0.
  repeat split; auto.
Qed.


(* Extracted target lemma. *)
Lemma ltl_initial_state_determ:
  forall p st1 st2,
    initial_state p st1 ->
    initial_state p st2 ->
    st1 = st2.
Proof.
  intros p st1 st2 H1 H2.
  destruct (ltl_initial_state_inv p st1 H1) as (b1 & f1 & m1 &
    Hinit1 & Hsym1 & Hfun1 & Hsig1 & Hst1).
  destruct (ltl_initial_state_inv p st2 H2) as (b2 & f2 & m2 &
    Hinit2 & Hsym2 & Hfun2 & Hsig2 & Hst2).
  subst st1; subst st2.

  (* Determine the unique initial memory. *)
  assert (Some m1 = Some m2) as Hmopt.
  { rewrite Hinit1 in Hinit2. exact Hinit2. }
  inversion Hmopt; subst m2.

  (* Determine the unique main function symbol, then function pointer. *)
  assert (Some b1 = Some b2) as Hbopt.
  { rewrite Hsym1 in Hsym2. exact Hsym2. }
  inversion Hbopt; subst b2.

  assert (Some f1 = Some f2) as Hfopt.
  { rewrite Hfun1 in Hfun2. exact Hfun2. }
  inversion Hfopt; subst f2.
  reflexivity.
Qed.

End CoqLoad_4b673094a205.
