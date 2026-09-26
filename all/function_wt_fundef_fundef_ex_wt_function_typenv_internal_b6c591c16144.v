(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_fundef_internal_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b6c591c16144.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_fundef_internal_inv:
  forall f,
    wt_fundef (Internal f) ->
    exists env, wt_function env f.
Proof.
  intros f H.
  inversion H; subst.
  eauto.
Qed.

End CoqLoad_b6c591c16144.
