(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_stmt_seq_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8443f89f9f10.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_stmt_seq_inv:
  forall tret e s1 s2 e',
    type_stmt tret e (Sseq s1 s2) = OK e' ->
    exists e1,
      type_stmt tret e s1 = OK e1 /\
      type_stmt tret e1 s2 = OK e'.
Proof.
  intros tret e s1 s2 e' H.
  simpl in H.
  remember (type_stmt tret e s1) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  exists e1.
  split; auto.
Qed.

End CoqLoad_8443f89f9f10.
