(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_stmt_store_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_541994f2c0a2.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_stmt_store_inv:
  forall tret e chunk a1 a2 e',
    type_stmt tret e (Sstore chunk a1 a2) = OK e' ->
    exists e1,
      type_expr e a1 Tptr = OK e1 /\
      type_expr e1 a2 (type_of_chunk chunk) = OK e'.
Proof.
  intros tret e chunk a1 a2 e' H.
  simpl in H.
  remember (type_expr e a1 Tptr) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  exists e1.
  split; auto.
Qed.

End CoqLoad_541994f2c0a2.
