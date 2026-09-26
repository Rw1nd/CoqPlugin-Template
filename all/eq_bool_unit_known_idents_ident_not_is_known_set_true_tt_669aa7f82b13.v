(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_is_known_set_other
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_669aa7f82b13.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_is_known_set_other:
  forall ki id x,
    x <> id ->
    is_known ki x = true ->
    is_known (PTree.set id tt ki) x = true.
Proof.
  intros ki id x Hneq H.
  unfold is_known in *.
  rewrite PTree.gso; auto.
Qed.

End CoqLoad_669aa7f82b13.
