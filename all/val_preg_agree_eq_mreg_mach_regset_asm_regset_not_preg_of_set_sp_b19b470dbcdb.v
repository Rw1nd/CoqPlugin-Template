(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: agree_set_other_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b19b470dbcdb.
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
Lemma agree_set_other_lemma:
  forall ms sp (rs: Asm.regset) (p: preg) v,
    agree ms sp rs ->
    p <> SP ->
    (forall r, p <> preg_of r) ->
    agree ms sp (Pregmap.set p v rs).
Proof.
  intros ms sp rs p v Hagree Hnsp Hnpreg.
  destruct Hagree as [Hsp Hspdef Hmregs].
  constructor.
  - rewrite Pregmap.gso; [exact Hsp | congruence].
  - exact Hspdef.
  - intro r. rewrite Pregmap.gso; [apply Hmregs | congruence].
Qed.

End CoqLoad_b19b470dbcdb.
