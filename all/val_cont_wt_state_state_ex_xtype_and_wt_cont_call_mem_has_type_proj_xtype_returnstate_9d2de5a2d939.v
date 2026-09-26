(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_state_return_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d2de5a2d939.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_state_return_inv:
  forall v k m,
    wt_state (Returnstate v k m) ->
    exists tret,
      Val.has_type v (proj_xtype tret) /\
      wt_cont_call k tret.
Proof.
  intros v k m H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_9d2de5a2d939.
