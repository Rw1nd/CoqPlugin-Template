(* Source: extracted_lemmas-gpt/compcert/compcert_27_backend_Asmgenproof0.v
   Target lemma: transl_code_at_pc_return_address_offset_lemma
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_08da92d22699.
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

Lemma transl_code_at_pc_inv_lemma:
  forall ge ra b f c ep tf tc,
    transl_code_at_pc ge ra b f c ep tf tc ->
    exists ofs,
      ra = Vptr b ofs /\
      Genv.find_funct_ptr ge b = Some (Internal f) /\
      transf_function f = OK tf /\
      transl_code f c ep = OK tc /\
      code_tail (Ptrofs.unsigned ofs) (fn_code tf) tc.
Proof.
  intros ge ra b f c ep tf tc H.
  inversion H; subst.
  exists ofs. repeat split; auto.
Qed.


(* Extracted target lemma. *)
Lemma transl_code_at_pc_return_address_offset_lemma:
  forall ge b ofs f c tf tc,
    transl_code_at_pc ge (Vptr b ofs) b f c false tf tc ->
    return_address_offset f c ofs.
Proof.
  intros ge b ofs f c tf tc H.
  destruct (transl_code_at_pc_inv_lemma ge (Vptr b ofs) b f c false tf tc H)
    as [ofs' [Hra [_ [Htransf [Htransl Htail]]]]].
  inversion Hra; subst.
  unfold return_address_offset.
  intros tf' tc' Htf Htc.
  rewrite Htransf in Htf. inversion Htf; subst.
  rewrite Htransl in Htc. inversion Htc; subst.
  exact Htail.
Qed.

End CoqLoad_08da92d22699.
