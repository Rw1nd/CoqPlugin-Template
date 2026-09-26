(* Source: extracted_lemmas-gpt/compcert/compcert_2_backend_Tunnelingproof.v
   Target lemma: user_code_invariant_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f85d7467a3ea.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST Linking.

From compcert Require Import Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL.

From compcert Require Import Tunnelingproof.

Require Import List Lia.


(* Extracted target lemma. *)
Lemma user_code_invariant_refl:
  forall c0 c,
    code_invariant c0 c c.
Proof.
  unfold code_invariant.
  intros.
  reflexivity.
Qed.

End CoqLoad_f85d7467a3ea.
