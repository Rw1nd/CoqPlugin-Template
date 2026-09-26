(* Source: extracted_lemmas-gpt/compcert/compcert_40_backend_RTLgen.v
   Target lemma: transl_fun_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_39a709bbbfc5.
From compcert Require Import Coqlib.

From compcert Require Errors.

From compcert Require Import Maps.

From compcert Require Import AST.

From compcert Require Import Integers.

From compcert Require Import Switch.

From compcert Require Import Op.

From compcert Require Import Registers.

From compcert Require Import CminorSel.

From compcert Require Import RTL.

From compcert Require Import RTLgen.

Require Import List.

Require Import String.

Require Import FunctionalExtensionality.

Require Import ProofIrrelevance.

Import ListNotations.

Local Open Scope string_scope.

Fixpoint exprlist_length (al : exprlist) : nat :=
  match al with
  | Enil => 0
  | Econs _ tl => S (exprlist_length tl)
  end.


(* Extracted target lemma. *)
Lemma transl_fun_eq:
  forall f,
    transl_fun f =
    bind (reserve_labels f.(fn_body) (PTree.empty node))
         (fun ngoto =>
            bind2 (add_vars init_mapping f.(CminorSel.fn_params))
                  (fun rparams map1 =>
                     bind2 (add_vars map1 f.(CminorSel.fn_vars))
                           (fun rvars map2 =>
                              bind new_reg
                                   (fun rret =>
                                      let orret := ret_reg f.(CminorSel.fn_sig) rret in
                                      bind (add_instr (Ireturn orret))
                                           (fun nret =>
                                              bind (transl_stmt map2 f.(CminorSel.fn_body)
                                                                 nret nil ngoto nret orret)
                                                   (fun nentry =>
                                                      ret (nentry, rparams))))))).
Proof.
  reflexivity.
Qed.

End CoqLoad_39a709bbbfc5.
