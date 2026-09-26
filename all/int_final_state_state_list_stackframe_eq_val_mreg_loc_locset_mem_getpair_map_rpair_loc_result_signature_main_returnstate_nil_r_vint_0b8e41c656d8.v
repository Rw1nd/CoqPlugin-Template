(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_final_state_result
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0b8e41c656d8.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_final_state_result :
  forall rs m r,
    Linear.final_state (Linear.Returnstate nil rs m) r ->
    Locmap.getpair (map_rpair Locations.R (loc_result signature_main)) rs =
    Vint r.
Proof.
  intros rs m r H.
  inversion H; auto.
Qed.

End CoqLoad_0b8e41c656d8.
