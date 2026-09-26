(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_initial_state_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_820661422703.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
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

End CoqLoad_820661422703.
