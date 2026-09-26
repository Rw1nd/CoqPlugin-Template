(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Ibuiltin_memcpy_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bc32f7f9203d.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Ibuiltin_memcpy_eq :
  forall dm approx an pc sz al dst src res s,
    transf_instr dm approx an pc
      (Ibuiltin (EF_memcpy sz al) (dst :: src :: nil) res s) =
    if nmem_contains (snd (an # pc)) (aaddr_arg (approx # pc) dst) sz
    then Ibuiltin (EF_memcpy sz al) (dst :: src :: nil) res s
    else Inop s.
Proof.
  reflexivity.
Qed.

End CoqLoad_bc32f7f9203d.
