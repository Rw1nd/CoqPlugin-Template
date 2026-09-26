(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: find_label_some_is_tail_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f3931efb21c0.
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
Lemma find_label_some_is_tail_lemma:
  forall lbl c c',
    find_label lbl c = Some c' ->
    is_tail c' c.
Proof.
  intros lbl c.
  induction c as [|i c IH]; intros c' H.
  - simpl in H. discriminate.
  - simpl in H.
    destruct (is_label lbl i) eqn:Hi.
    + inversion H; subst.
      apply is_tail_cons.
      apply is_tail_refl.
    + specialize (IH _ H).
      eapply is_tail_cons; eauto.
Qed.

End CoqLoad_f3931efb21c0.
