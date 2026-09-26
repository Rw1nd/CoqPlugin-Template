(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_stmt_call_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_951b00c6089e.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_stmt_call_inv:
  forall tret e optid sg fn args e',
    type_stmt tret e (Scall optid sg fn args) = OK e' ->
    exists e1 e2,
      type_expr e fn Tptr = OK e1 /\
      type_exprlist e1 args (proj_sig_args sg) = OK e2 /\
      opt_set e2 optid (proj_sig_res sg) = OK e'.
Proof.
  intros tret e optid sg fn args e' H.
  simpl in H.
  remember (type_expr e fn Tptr) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  remember (type_exprlist e1 args (proj_sig_args sg)) as r2 eqn:HR2.
  destruct r2 as [e2 | msg2]; simpl in H; try discriminate.
  exists e1.
  exists e2.
  split; auto.
Qed.

End CoqLoad_951b00c6089e.
