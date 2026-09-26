(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_expect_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c5d047253631.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_expect_refl:
  forall e t, expect e t t = OK e.
Proof.
  intros e t.
  unfold expect.
  destruct (typ_eq t t) as [HT | HN].
  - reflexivity.
  - exfalso; exact (HN eq_refl).
Qed.

End CoqLoad_c5d047253631.
