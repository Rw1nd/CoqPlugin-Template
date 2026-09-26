(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_env_set
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f9bb9b766f04.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_wt_env_set:
  forall env e id v,
    wt_env env e ->
    Val.has_type v (env id) ->
    wt_env env (PTree.set id v e).
Proof.
  intros env e id v Hwt Hty.
  unfold wt_env in *.
  intros id0 v0 Hget.
  destruct (peq id0 id).
  - subst.
    rewrite PTree.gss in Hget.
    inversion Hget; subst.
    exact Hty.
  - rewrite PTree.gso in Hget; auto.
Qed.

End CoqLoad_f9bb9b766f04.
