(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_safe_expr_monotone
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f9d687f2f814.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_safe_expr_monotone:
  forall ki ki' a,
    (forall id, is_known ki id = true -> is_known ki' id = true) ->
    safe_expr ki a = true ->
    safe_expr ki' a = true.
Proof.
  intros ki ki' a Hinc Hsafe.
  induction a; simpl in *.
  - apply Hinc; auto.
  - reflexivity.
  - apply andb_true_iff in Hsafe.
    destruct Hsafe as [H1 H2].
    rewrite H1.
    rewrite (IHa H2).
    reflexivity.
  - apply andb_true_iff in Hsafe.
    destruct Hsafe as [H12 H3].
    apply andb_true_iff in H12.
    destruct H12 as [H1 H2].
    rewrite H1.
    rewrite (IHa1 H2).
    rewrite (IHa2 H3).
    reflexivity.
  - discriminate.
Qed.

End CoqLoad_f9d687f2f814.
