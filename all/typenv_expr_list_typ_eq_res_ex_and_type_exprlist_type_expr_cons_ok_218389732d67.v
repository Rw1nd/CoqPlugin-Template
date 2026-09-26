(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_exprlist_cons_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_218389732d67.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_exprlist_cons_inv:
  forall e a al t tl e',
    type_exprlist e (a :: al) (t :: tl) = OK e' ->
    exists e1,
      type_expr e a t = OK e1 /\
      type_exprlist e1 al tl = OK e'.
Proof.
  intros e a al t tl e' H.
  simpl in H.
  remember (type_expr e a t) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  exists e1.
  split; auto.
Qed.

End CoqLoad_218389732d67.
