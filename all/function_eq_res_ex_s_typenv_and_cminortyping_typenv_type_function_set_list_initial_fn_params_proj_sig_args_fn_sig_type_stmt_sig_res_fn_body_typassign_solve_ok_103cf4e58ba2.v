(* Source: extracted_lemmas-gpt/compcert/compcert_7_backend_Cminortyping.v
   Target lemma: user_type_function_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_103cf4e58ba2.
From compcert Require Import Coqlib Maps Errors.

From compcert Require Import AST Integers Floats Values Memory Globalenvs Events Smallstep.

From compcert.backend Require Import Cminortyping.

From compcert Require Import Cminor Unityping.

(* The CompCert [Cminortyping] file defines [default] inside the [RTLtypes] module.
   The extracted lemmas below expect [default] to be available at the toplevel. *)
Definition default := Cminortyping.RTLtypes.default.


(* Extracted target lemma. *)
Lemma user_type_function_inv:
  forall f env,
    type_function f = OK env ->
    exists e1 e2,
      S.set_list S.initial f.(fn_params) (proj_sig_args f.(fn_sig)) = OK e1 /\
      type_stmt f.(fn_sig).(sig_res) e1 f.(fn_body) = OK e2 /\
      S.solve e2 = OK env.
Proof.
  intros f env H.
  unfold type_function in H.
  remember (S.set_list S.initial f.(fn_params) (proj_sig_args f.(fn_sig))) as r1 eqn:HR1.
  destruct r1 as [e1 | msg1]; simpl in H; try discriminate.
  remember (type_stmt f.(fn_sig).(sig_res) e1 f.(fn_body)) as r2 eqn:HR2.
  destruct r2 as [e2 | msg2]; simpl in H; try discriminate.
  exists e1.
  exists e2.
  split; auto.
Qed.

End CoqLoad_103cf4e58ba2.
