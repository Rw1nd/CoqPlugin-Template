(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: preg_notin_in_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f81158c76017.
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
Lemma preg_notin_in_lemma:
  forall p rl r,
    preg_notin p rl ->
    In r rl ->
    p <> preg_of r.
Proof.
  intros p rl.
  induction rl as [|a rl IH]; intros r Hnot Hin.
  - inversion Hin.
  - destruct rl as [|b rl'].
    + simpl in Hnot.
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      * subst. exact Hnot.
      * inversion Hin.
    + simpl in Hnot.
      destruct Hnot as [Hna Hrest].
      simpl in Hin.
      destruct Hin as [Hin | Hin].
      * subst. exact Hna.
      * eapply IH; eauto.
Qed.

End CoqLoad_f81158c76017.
