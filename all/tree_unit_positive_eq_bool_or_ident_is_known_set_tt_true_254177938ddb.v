(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_is_known_set_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_254177938ddb.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_is_known_set_inv:
  forall ki id x,
    is_known (PTree.set id tt ki) x = true ->
    x = id \/ is_known ki x = true.
Proof.
  intros ki id x H.
  destruct (peq x id).
  - left; auto.
  - right.
    unfold is_known in *.
    rewrite PTree.gso in H; auto.
Qed.

End CoqLoad_254177938ddb.
