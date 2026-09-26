(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_Stailcall_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fb91c91b309b.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_stmt_Stailcall_inv:
  forall env tret sg fn args,
    wt_stmt env tret (Stailcall sg fn args) ->
    wt_expr env fn Tptr /\
    list_forall2 (wt_expr env) args (proj_sig_args sg) /\
    sg.(sig_res) = tret.
Proof.
  intros env tret sg fn args H.
  inversion H; subst.
  repeat split; auto.
Qed.

End CoqLoad_fb91c91b309b.
