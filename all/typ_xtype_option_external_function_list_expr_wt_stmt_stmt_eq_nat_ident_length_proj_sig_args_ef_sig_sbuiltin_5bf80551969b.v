(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_builtin_args_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5bf80551969b.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.

Lemma user_list_forall2_length:
  forall (A B: Type) (P: A -> B -> Prop) l1 l2,
    list_forall2 P l1 l2 ->
    List.length l1 = List.length l2.
Proof.
  intros A B P l1 l2 H.
  induction H; simpl; auto.
Qed.

Lemma user_wt_stmt_Sbuiltin_inv:
  forall env tret optid ef args,
    wt_stmt env tret (Sbuiltin optid ef args) ->
    list_forall2 (wt_expr env) args (proj_sig_args (ef_sig ef)) /\
    wt_opt_assign env optid (ef_sig ef).(sig_res).
Proof.
  intros env tret optid ef args H.
  inversion H; subst.
  auto.
Qed.


(* Extracted target lemma. *)
Lemma user_wt_stmt_builtin_args_length:
  forall env tret optid ef args,
    wt_stmt env tret (Sbuiltin optid ef args) ->
    List.length args = List.length (proj_sig_args (ef_sig ef)).
Proof.
  intros env tret optid ef args H.
  destruct (user_wt_stmt_Sbuiltin_inv env tret optid ef args H) as [Hargs Hdst].
  apply user_list_forall2_length in Hargs.
  exact Hargs.
Qed.

End CoqLoad_5bf80551969b.
