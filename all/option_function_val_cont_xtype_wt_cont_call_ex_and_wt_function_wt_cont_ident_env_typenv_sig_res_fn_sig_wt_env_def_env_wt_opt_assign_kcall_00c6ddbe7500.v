(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_cont_call_Kcall_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_00c6ddbe7500.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_cont_call_Kcall_inv:
  forall optid f sp e k tret,
    wt_cont_call (Kcall optid f sp e k) tret ->
    exists env,
      wt_function env f /\
      wt_cont env f.(fn_sig).(sig_res) k /\
      wt_env env e /\
      def_env f e /\
      wt_opt_assign env optid tret.
Proof.
  intros optid f sp e k tret H.
  inversion H; subst.
  eauto 10.
Qed.

End CoqLoad_00c6ddbe7500.
