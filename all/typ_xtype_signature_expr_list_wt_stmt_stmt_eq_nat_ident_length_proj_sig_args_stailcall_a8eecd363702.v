(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_wt_stmt_tailcall_args_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a8eecd363702.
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

Lemma user_wt_stmt_Stailcall_inv:
  forall env tret sg fn args,
    wt_stmt env tret (Stailcall sg fn args) ->
    wt_expr env fn Tptr /\
    list_forall2 (wt_expr env) args (proj_sig_args sg) /\
    sg.(sig_res) = tret.
Proof.
  intros env tret sg fn args H.
  inversion H; subst.
  repeat split; auto.
Qed.


(* Extracted target lemma. *)
Lemma user_wt_stmt_tailcall_args_length:
  forall env tret sg fn args,
    wt_stmt env tret (Stailcall sg fn args) ->
    List.length args = List.length (proj_sig_args sg).
Proof.
  intros env tret sg fn args H.
  destruct (user_wt_stmt_Stailcall_inv env tret sg fn args H) as [Hfn [Hargs Hres]].
  apply user_list_forall2_length in Hargs.
  exact Hargs.
Qed.

End CoqLoad_a8eecd363702.
