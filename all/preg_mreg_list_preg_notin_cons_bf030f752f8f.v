(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: preg_notin_tail_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bf030f752f8f.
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

Lemma preg_notin_cons_inv_lemma:
  forall p r rl,
    preg_notin p (r :: rl) ->
    p <> preg_of r /\ preg_notin p rl.
Proof.
  intros p r rl H.
  destruct rl as [|r1 rl'].
  - simpl in H. split; auto. simpl. exact I.
  - simpl in H. exact H.
Qed.


(* Extracted target lemma. *)
Lemma preg_notin_tail_lemma:
  forall p r rl,
    preg_notin p (r :: rl) ->
    preg_notin p rl.
Proof.
  intros p r rl H.
  destruct (preg_notin_cons_inv_lemma p r rl H) as [H1 H2].
  exact H2.
Qed.

End CoqLoad_bf030f752f8f.
