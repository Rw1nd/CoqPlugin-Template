(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_expect_ok_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1bb186ad477e.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_expect_ok_inv:
  forall e t1 t2 e',
    expect e t1 t2 = OK e' ->
    e' = e /\ t1 = t2.
Proof.
  intros e t1 t2 e' H.
  unfold expect in H.
  destruct (typ_eq t1 t2) as [Hteq | Htneq].
  - inversion H; subst.
    split; auto.
  - discriminate.
Qed.

End CoqLoad_1bb186ad477e.
