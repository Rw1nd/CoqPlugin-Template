(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_state_normal_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_487154f85de0.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_state_normal_inv:
  forall f s k sp e m,
    wt_state (State f s k sp e m) ->
    exists env,
      wt_function env f /\
      wt_stmt env f.(fn_sig).(sig_res) s /\
      wt_cont env f.(fn_sig).(sig_res) k /\
      wt_env env e /\
      def_env f e.
Proof.
  intros f s k sp e m H.
  inversion H; subst.
  eauto 10.
Qed.

End CoqLoad_487154f85de0.
