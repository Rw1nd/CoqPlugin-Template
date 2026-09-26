(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_expr_load_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5f1eb3c93ee7.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_expr_load_inv:
  forall e chunk a t e',
    type_expr e (Eload chunk a) t = OK e' ->
    exists e1,
      type_expr e a Tptr = OK e1 /\
      expect e1 (type_of_chunk chunk) t = OK e'.
Proof.
  intros e chunk a t e' H.
  simpl in H.
  remember (type_expr e a Tptr) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  exists e1.
  split; auto.
Qed.

End CoqLoad_5f1eb3c93ee7.
