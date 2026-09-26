(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_def_env_lookup
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_90952a5ce88d.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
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

End CoqLoad_90952a5ce88d.
