(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_initial_state_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_34d393a8faba.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_initial_state_inv :
  forall p s,
    Linear.initial_state p s ->
    exists b, exists f, exists m0,
      Genv.init_mem p = Some m0 /\
      Genv.find_symbol (Genv.globalenv p) p.(prog_main) = Some b /\
      Genv.find_funct_ptr (Genv.globalenv p) b = Some f /\
      Linear.funsig f = signature_main /\
      s = Linear.Callstate nil f (Locmap.init Vundef) m0.
Proof.
  intros p s H.
  inversion H; subst.
  eexists; eexists; eexists.
  repeat split; eauto.
Qed.

End CoqLoad_34d393a8faba.
