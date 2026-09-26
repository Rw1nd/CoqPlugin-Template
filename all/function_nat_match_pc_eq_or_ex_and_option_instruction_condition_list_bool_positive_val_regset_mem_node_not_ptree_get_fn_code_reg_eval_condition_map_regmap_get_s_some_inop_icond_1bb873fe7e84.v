(* Source: extracted_lemmas-gpt/compcert/compcert_54_backend_Constpropproof.v
   Target lemma: user_match_pc_succ_nontrivial_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1bb873fe7e84.
From compcert Require Import Coqlib Maps Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Values Builtins Events Memory Globalenvs Smallstep.

From compcert Require Import Compopts Machregs.

From compcert Require Import Op Registers RTL.

From compcert Require Import Liveness ValueDomain ValueAOp ValueAnalysis.

From compcert Require Import Constpropproof.

Lemma user_match_pc_succ_inv:
  forall f rs m n pc pc',
    match_pc f rs m (S n) pc pc' ->
    pc = pc' \/
    (exists s,
        f.(fn_code) ! pc = Some (Inop s) /\
        match_pc f rs m n s pc') \/
    (exists cond args s1 s2,
        f.(fn_code) ! pc = Some (Icond cond args s1 s2) /\
        (forall b,
            eval_condition cond (rs ## args) m = Some b ->
            match_pc f rs m n (if b then s1 else s2) pc')).
Proof.
  intros f rs m n pc pc' H.
  inversion H; subst.
  - left; reflexivity.
  - right; left.
    exists s.
    split; [assumption | assumption].
  - right; right.
    exists cond, args, s1, s2.
    split; [assumption | assumption].
Qed.


(* Extracted target lemma. *)
Lemma user_match_pc_succ_nontrivial_inv:
  forall f rs m n pc pc',
    match_pc f rs m (S n) pc pc' ->
    pc <> pc' ->
    (exists s,
        f.(fn_code) ! pc = Some (Inop s) /\
        match_pc f rs m n s pc') \/
    (exists cond args s1 s2,
        f.(fn_code) ! pc = Some (Icond cond args s1 s2) /\
        (forall b,
            eval_condition cond (rs ## args) m = Some b ->
            match_pc f rs m n (if b then s1 else s2) pc')).
Proof.
  intros f rs m n pc pc' H Hneq.
  destruct (user_match_pc_succ_inv _ _ _ _ _ _ H) as [Heq | [Hnop | Hcond]].
  - contradiction.
  - left; exact Hnop.
  - right; exact Hcond.
Qed.

End CoqLoad_1bb873fe7e84.
