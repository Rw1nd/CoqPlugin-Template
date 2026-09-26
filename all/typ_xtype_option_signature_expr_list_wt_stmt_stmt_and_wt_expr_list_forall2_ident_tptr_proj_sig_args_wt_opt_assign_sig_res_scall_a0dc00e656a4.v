(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_Scall_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a0dc00e656a4.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_stmt_Scall_inv:
  forall env tret optid sg fn args,
    wt_stmt env tret (Scall optid sg fn args) ->
    wt_expr env fn Tptr /\
    list_forall2 (wt_expr env) args (proj_sig_args sg) /\
    wt_opt_assign env optid sg.(sig_res).
Proof.
  intros env tret optid sg fn args H.
  inversion H; subst.
  repeat split; auto.
Qed.

End CoqLoad_a0dc00e656a4.
