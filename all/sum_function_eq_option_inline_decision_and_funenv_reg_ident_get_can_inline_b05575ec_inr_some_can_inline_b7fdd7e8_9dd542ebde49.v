(* Source: extracted_lemmas-gpt/compcert/compcert_37_backend_Inlining.v
   Target lemma: can_inline_can_inline_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9dd542ebde49.
From compcert Require Import Coqlib Wfsimpl Maps Errors Integers.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

From compcert Require Import Inlining.

Require Import Coq.Lists.List.

Require Import Coq.Logic.ProofIrrelevance.

Require Import Lia.

Lemma can_inline_inv:
  forall fenv ros,
    match can_inline fenv ros with
    | Cannot_inline _ _ => True
    | Can_inline _ _ id f P Q => ros = inr id /\ PTree.get id fenv = Some f
    end.
Admitted.


(* Extracted target lemma. *)
Lemma can_inline_can_inline_inv:
  forall fenv ros id f P Q,
    can_inline fenv ros = Can_inline fenv ros id f P Q ->
    ros = inr id /\ PTree.get id fenv = Some f.
Proof.
  intros.
  pose proof (can_inline_inv fenv ros) as K.
  rewrite H in K.
  exact K.
Qed.

End CoqLoad_9dd542ebde49.
