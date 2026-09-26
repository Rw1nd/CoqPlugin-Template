(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Lgoto_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bab1dd7089be.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Lgoto_inv :
  forall (ge : Linear.genv) s f sp lbl b rs m t st',
    Linear.step ge
      (Linear.State s f sp (Linear.Lgoto lbl :: b) rs m)
      t st' ->
    exists b',
      Linear.find_label lbl (Linear.fn_code f) = Some b' /\
      t = E0 /\
      st' = Linear.State s f sp b' rs m.
Proof.
  intros ge s f sp lbl b rs m t st' H.
  inversion H; subst; try discriminate.
  eexists.
  repeat split; eauto.
Qed.

End CoqLoad_bab1dd7089be.
