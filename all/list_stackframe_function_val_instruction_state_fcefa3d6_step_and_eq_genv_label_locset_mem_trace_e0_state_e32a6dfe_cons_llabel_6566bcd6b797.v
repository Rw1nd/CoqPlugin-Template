(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_step_Llabel_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6566bcd6b797.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_step_Llabel_inv :
  forall (ge : Linear.genv) s f sp lbl b rs m t st',
    Linear.step ge
      (Linear.State s f sp (Linear.Llabel lbl :: b) rs m)
      t st' ->
    t = E0 /\
    st' = Linear.State s f sp b rs m.
Proof.
  intros ge s f sp lbl b rs m t st' H.
  inversion H; subst; try discriminate.
  split; reflexivity.
Qed.

End CoqLoad_6566bcd6b797.
