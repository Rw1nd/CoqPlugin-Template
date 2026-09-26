(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: match_stack_cons_inv_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a41a2bdbf163.
From compcert Require Import Coqlib.

From compcert Require Intv.

From compcert Require Import AST.

From compcert Require Import Errors.

From compcert Require Import Integers.

From compcert Require Import Floats.

From compcert Require Import Values.

From compcert Require Import Memory.

From compcert Require Import Globalenvs.

From compcert Require Import Events.

From compcert Require Import Smallstep.

From compcert Require Import Locations.

From compcert Require Import Mach.

From compcert Require Import Asm.

From compcert Require Import Asmgen.

From compcert Require Import Conventions.

From compcert Require Import backend.Asmgenproof0.

Require Import Lia.

Require Import List.

Open Scope list_scope.


(* Extracted target lemma. *)
Lemma match_stack_cons_inv_lemma:
  forall ge fb sp ra c s,
    match_stack ge (Stackframe fb sp ra c :: s) ->
    exists f tf tc,
      Genv.find_funct_ptr ge fb = Some (Internal f) /\
      transl_code_at_pc ge ra fb f c false tf tc /\
      sp <> Vundef /\
      match_stack ge s.
Proof.
  intros ge fb sp ra c s H.
  inversion H; subst.
  eexists; eexists; eexists; repeat split; eauto.
Qed.

End CoqLoad_a41a2bdbf163.
