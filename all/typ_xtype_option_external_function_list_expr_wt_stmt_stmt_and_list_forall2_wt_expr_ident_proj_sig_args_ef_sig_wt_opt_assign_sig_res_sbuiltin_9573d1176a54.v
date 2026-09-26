(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_Sbuiltin_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9573d1176a54.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_stmt_Sbuiltin_inv:
  forall env tret optid ef args,
    wt_stmt env tret (Sbuiltin optid ef args) ->
    list_forall2 (wt_expr env) args (proj_sig_args (ef_sig ef)) /\
    wt_opt_assign env optid (ef_sig ef).(sig_res).
Proof.
  intros env tret optid ef args H.
  inversion H; subst.
  auto.
Qed.

End CoqLoad_9573d1176a54.
