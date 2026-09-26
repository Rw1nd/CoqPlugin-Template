(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_function_type_function_ok
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_cf825e4ac1d2.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.

Lemma user_wt_function_inv:
  forall env f,
    wt_function env f ->
    type_function f = OK env /\
    List.map env f.(fn_params) = proj_sig_args f.(fn_sig) /\
    wt_stmt env f.(fn_sig).(sig_res) f.(fn_body).
Proof.
  intros env f H.
  inversion H; subst.
  repeat split; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_wt_function_type_function_ok:
  forall env f,
    wt_function env f ->
    type_function f = OK env.
Proof.
  intros env f H.
  destruct (user_wt_function_inv env f H) as [A B].
  exact A.
Qed.

End CoqLoad_cf825e4ac1d2.
