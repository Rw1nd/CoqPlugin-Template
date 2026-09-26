(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_stmt_builtin_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5eee949ebef6.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_stmt_builtin_inv:
  forall tret e optid ef args e',
    type_stmt tret e (Sbuiltin optid ef args) = OK e' ->
    exists e1,
      type_exprlist e args (proj_sig_args (ef_sig ef)) = OK e1 /\
      opt_set e1 optid (proj_sig_res (ef_sig ef)) = OK e'.
Proof.
  intros tret e optid ef args e' H.
  simpl in H.
  remember (type_exprlist e args (proj_sig_args (ef_sig ef))) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  exists e1.
  split; auto.
Qed.

End CoqLoad_5eee949ebef6.
