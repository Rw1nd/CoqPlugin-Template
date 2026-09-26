(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_def_env_set
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_96b5ee9a4078.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_def_env_set:
  forall f e id v,
    def_env f e ->
    def_env f (PTree.set id v e).
Proof.
  intros f e id v Hdef.
  unfold def_env in *.
  intros id0 Hin.
  destruct (peq id0 id).
  - subst. exists v. rewrite PTree.gss. reflexivity.
  - destruct (Hdef id0 Hin) as [v0 Hv0].
    exists v0.
    rewrite PTree.gso; auto.
Qed.

End CoqLoad_96b5ee9a4078.
