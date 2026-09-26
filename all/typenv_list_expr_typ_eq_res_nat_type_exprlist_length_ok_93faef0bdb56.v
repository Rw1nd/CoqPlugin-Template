(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_exprlist_ok_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_93faef0bdb56.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_exprlist_ok_length:
  forall e al tl e',
    type_exprlist e al tl = OK e' ->
    List.length al = List.length tl.
Proof.
  intros e al tl e' H.
  revert e tl e' H.
  induction al as [|a al IH]; intros e tl e' H.
  - destruct tl; simpl in H; try discriminate.
    inversion H; reflexivity.
  - destruct tl as [|t tl]; simpl in H; try discriminate.
    remember (type_expr e a t) as r1 eqn:HR1.
    destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
    simpl.
    f_equal.
    eapply IH; eauto.
Qed.

End CoqLoad_93faef0bdb56.
