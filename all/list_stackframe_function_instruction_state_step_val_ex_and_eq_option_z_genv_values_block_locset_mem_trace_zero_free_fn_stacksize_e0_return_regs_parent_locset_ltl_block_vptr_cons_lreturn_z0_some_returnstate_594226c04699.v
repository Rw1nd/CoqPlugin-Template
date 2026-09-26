(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_step_Lreturn_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_594226c04699.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_step_Lreturn_inv:
  forall ge s f sp bb rs m t st,
    step ge (Block s f (Vptr sp Ptrofs.zero) (Lreturn :: bb) rs m) t st ->
    exists m1,
      Mem.free m sp 0 (fn_stacksize f) = Some m1 /\
      t = E0 /\
      st = Returnstate s (return_regs (parent_locset s) rs) m1.
Proof.
  intros ge s f sp bb rs m t st H.
  inversion H; subst; try discriminate.
  eexists.
  repeat split; eauto.
Qed.

End CoqLoad_594226c04699.
