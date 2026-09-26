(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_assign_binop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_81e48b505845.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_assign_binop_inv:
  forall e id op a1 a2 e',
    type_assign e id (Ebinop op a1 a2) = OK e' ->
    exists targ1 targ2 tres e1 e2,
      type_binop op = (targ1, targ2, tres) /\
      type_expr e a1 targ1 = OK e1 /\
      type_expr e1 a2 targ2 = OK e2 /\
      S.set e2 id tres = OK e'.
Proof.
  intros e id op a1 a2 e' H.
  simpl in H.
  remember (type_binop op) as p eqn:HT.
  destruct p as [[targ1 targ2] tres].
  remember (type_expr e a1 targ1) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  remember (type_expr e1 a2 targ2) as r2 eqn:HR2.
  destruct r2 as [e2 | msg2]; simpl in H; try discriminate.
  exists targ1.
  exists targ2.
  exists tres.
  exists e1.
  exists e2.
  split; auto.
Qed.

End CoqLoad_81e48b505845.
