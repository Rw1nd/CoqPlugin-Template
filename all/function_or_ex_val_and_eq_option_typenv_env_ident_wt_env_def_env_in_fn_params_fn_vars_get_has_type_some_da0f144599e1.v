(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_env_def_env_lookup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_da0f144599e1.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.

Lemma user_def_env_lookup:
  forall f e id,
    def_env f e ->
    In id f.(fn_params) \/ In id f.(fn_vars) ->
    exists v, e ! id = Some v.
Proof.
  intros f e id Hdef Hin.
  unfold def_env in Hdef.
  auto.
Qed.


(* Extracted target lemma. *)
Lemma user_wt_env_def_env_lookup:
  forall env f e id,
    wt_env env e ->
    def_env f e ->
    In id f.(fn_params) \/ In id f.(fn_vars) ->
    exists v, e ! id = Some v /\ Val.has_type v (env id).
Proof.
  intros env f e id Hwt Hdef Hin.
  destruct (user_def_env_lookup f e id Hdef Hin) as [v Hv].
  exists v.
  split; auto.
Qed.

End CoqLoad_da0f144599e1.
