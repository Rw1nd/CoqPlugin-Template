(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_expr_const_ok_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_320701ebea39.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.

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


(* Extracted target lemma. *)
Lemma user_type_expr_const_ok_inv:
  forall e c t e',
    type_expr e (Econst c) t = OK e' ->
    e' = e /\ t = type_constant c.
Proof.
  intros e c t e' H.
  apply user_expect_ok_inv in H.
  destruct H as [A B].
  split; auto.
Qed.

End CoqLoad_320701ebea39.
