(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_is_known_set_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_33eb7086daab.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_is_known_set_same:
  forall ki id,
    is_known (PTree.set id tt ki) id = true.
Proof.
  intros ki id.
  unfold is_known.
  rewrite PTree.gss.
  reflexivity.
Qed.

End CoqLoad_33eb7086daab.
