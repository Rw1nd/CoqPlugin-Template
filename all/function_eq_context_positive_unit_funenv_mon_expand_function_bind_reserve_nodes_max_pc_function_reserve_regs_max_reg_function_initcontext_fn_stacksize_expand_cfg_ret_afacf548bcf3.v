(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: expand_function_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_afacf548bcf3.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.


(* Extracted target lemma. *)
Lemma expand_function_unfold:
  forall fenv f,
    expand_function fenv f =
    bind (reserve_nodes (max_pc_function f))
         (fun dpc =>
            bind (reserve_regs (max_reg_function f))
                 (fun dreg =>
                    let ctx := initcontext dpc dreg (max_reg_function f) f.(fn_stacksize) in
                    bind (expand_cfg fenv ctx f) (fun _ => ret ctx))).
Proof.
  reflexivity.
Qed.

End CoqLoad_afacf548bcf3.
