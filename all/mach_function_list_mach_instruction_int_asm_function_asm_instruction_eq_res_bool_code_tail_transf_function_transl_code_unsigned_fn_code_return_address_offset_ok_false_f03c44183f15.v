(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: return_address_offset_intro_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_f03c44183f15.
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
Lemma return_address_offset_intro_lemma:
  forall f c ofs,
    (forall tf tc,
       transf_function f = OK tf ->
       transl_code f c false = OK tc ->
       code_tail (Ptrofs.unsigned ofs) (fn_code tf) tc) ->
    return_address_offset f c ofs.
Proof.
  intros. exact H.
Qed.

End CoqLoad_f03c44183f15.
