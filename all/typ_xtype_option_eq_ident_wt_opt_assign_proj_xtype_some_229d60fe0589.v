(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_opt_assign_Some_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_229d60fe0589.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_opt_assign_Some_inv:
  forall env id ty,
    wt_opt_assign env (Some id) ty ->
    proj_xtype ty = env id.
Proof.
  intros env id ty H.
  exact H.
Qed.

End CoqLoad_229d60fe0589.
