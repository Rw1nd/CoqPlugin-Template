(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_assign_var_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_127d3a88400a.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_assign_var_inv:
  forall e id id' e',
    type_assign e id (Evar id') = OK e' ->
    exists changed e1,
      S.move e id id' = OK (changed, e1) /\ e' = e1.
Proof.
  intros e id id' e' H.
  simpl in H.
  remember (S.move e id id') as r eqn:HR.
  destruct r as [[changed e1] | msg]; simpl in H; try discriminate.
  inversion H; subst.
  exists changed.
  exists e'.
  split; auto.
Qed.

End CoqLoad_127d3a88400a.
