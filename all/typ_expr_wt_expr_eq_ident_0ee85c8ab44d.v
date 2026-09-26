(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_expr_type_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0ee85c8ab44d.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.

Lemma user_wt_expr_Evar_inv:
  forall env id t,
    wt_expr env (Evar id) t ->
    t = env id.
Proof.
  intros env id t H.
  inversion H; subst; auto.
Qed.

Lemma user_wt_expr_Econst_inv:
  forall env c t,
    wt_expr env (Econst c) t ->
    t = type_constant c.
Proof.
  intros env c t H.
  inversion H; subst; auto.
Qed.

Lemma user_wt_expr_Eunop_inv:
  forall env op a t,
    wt_expr env (Eunop op a) t ->
    exists targ,
      type_unop op = (targ, t) /\ wt_expr env a targ.
Proof.
  intros env op a t H.
  inversion H; subst.
  eauto.
Qed.

Lemma user_wt_expr_Ebinop_inv:
  forall env op a1 a2 t,
    wt_expr env (Ebinop op a1 a2) t ->
    exists targ1 targ2,
      type_binop op = (targ1, targ2, t) /\
      wt_expr env a1 targ1 /\
      wt_expr env a2 targ2.
Proof.
  intros env op a1 a2 t H.
  inversion H; subst.
  eauto.
Qed.

Lemma user_wt_expr_Eload_inv:
  forall env chunk a t,
    wt_expr env (Eload chunk a) t ->
    wt_expr env a Tptr /\ t = type_of_chunk chunk.
Proof.
  intros env chunk a t H.
  inversion H; subst.
  auto.
Qed.


(* Extracted target lemma. *)
Lemma user_wt_expr_type_unique:
  forall env a t1 t2,
    wt_expr env a t1 ->
    wt_expr env a t2 ->
    t1 = t2.
Proof.
  intros env a t1 t2 H1.
  revert t2.
  induction H1; intros t2 H2.
  - apply user_wt_expr_Evar_inv in H2.
    symmetry; exact H2.
  - apply user_wt_expr_Econst_inv in H2.
    symmetry; exact H2.
  - apply user_wt_expr_Eunop_inv in H2.
    destruct H2 as [targ2 [HT2 HWT2]].
    rewrite H in HT2.
    inversion HT2.
    reflexivity.
  - apply user_wt_expr_Ebinop_inv in H2.
    destruct H2 as [u1 [u2 [HT2 [HA1 HA2]]]].
    rewrite H in HT2.
    inversion HT2.
    reflexivity.
  - apply user_wt_expr_Eload_inv in H2.
    destruct H2 as [HA HT2].
    symmetry; exact HT2.
Qed.

End CoqLoad_0ee85c8ab44d.
