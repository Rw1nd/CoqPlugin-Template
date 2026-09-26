(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_safe_expr_known_id_param_or_var
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_09a154748c58.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.

Lemma user_is_known_set_same:
  forall ki id,
    is_known (PTree.set id tt ki) id = true.
Proof.
  intros ki id.
  unfold is_known.
  rewrite PTree.gss.
  reflexivity.
Qed.

Lemma user_is_known_set_other:
  forall ki id x,
    x <> id ->
    is_known ki x = true ->
    is_known (PTree.set id tt ki) x = true.
Proof.
  intros ki id x Hneq H.
  unfold is_known in *.
  rewrite PTree.gso; auto.
Qed.

Lemma user_is_known_fold_left_set:
  forall l ki x,
    is_known ki x = true \/ In x l ->
    is_known
      (List.fold_left
         (fun (ki0 : known_idents) (id : ident) => PTree.set id tt ki0) l ki) x = true.
Proof.
  induction l as [|a l IH]; intros ki x H; simpl.
  - destruct H as [H | H]; auto.
  - apply IH.
    destruct H as [H | H].
    + left.
      destruct (peq x a).
      * subst. apply user_is_known_set_same.
      * apply user_is_known_set_other; auto.
    + destruct H as [H | H].
      * subst. left. apply user_is_known_set_same.
      * right. auto.
Qed.

Lemma user_known_id_param:
  forall f id,
    In id f.(fn_params) ->
    is_known (known_id f) id = true.
Proof.
  intros f id H.
  unfold known_id.
  simpl.
  apply user_is_known_fold_left_set.
  left.
  apply user_is_known_fold_left_set.
  right.
  exact H.
Qed.

Lemma user_known_id_var:
  forall f id,
    In id f.(fn_vars) ->
    is_known (known_id f) id = true.
Proof.
  intros f id H.
  unfold known_id.
  simpl.
  apply user_is_known_fold_left_set.
  right.
  exact H.
Qed.

Lemma user_known_id_param_or_var:
  forall f id,
    In id f.(fn_params) \/ In id f.(fn_vars) ->
    is_known (known_id f) id = true.
Proof.
  intros f id H.
  destruct H as [H | H].
  - apply user_known_id_param; auto.
  - apply user_known_id_var; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_safe_expr_known_id_param_or_var:
  forall f id,
    In id f.(fn_params) \/ In id f.(fn_vars) ->
    safe_expr (known_id f) (Evar id) = true.
Proof.
  intros f id H.
  simpl.
  apply user_known_id_param_or_var.
  exact H.
Qed.

End CoqLoad_09a154748c58.
