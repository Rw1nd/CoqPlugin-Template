(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_assign_unop_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ca0591c13bea.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_assign_unop_inv:
  forall e id op a e',
    type_assign e id (Eunop op a) = OK e' ->
    exists targ tres e1,
      type_unop op = (targ, tres) /\
      type_expr e a targ = OK e1 /\
      S.set e1 id tres = OK e'.
Proof.
  intros e id op a e' H.
  simpl in H.
  remember (type_unop op) as p eqn:HT.
  destruct p as [targ tres].
  remember (type_expr e a targ) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  exists targ.
  exists tres.
  exists e1.
  split; auto.
Qed.

End CoqLoad_ca0591c13bea.
