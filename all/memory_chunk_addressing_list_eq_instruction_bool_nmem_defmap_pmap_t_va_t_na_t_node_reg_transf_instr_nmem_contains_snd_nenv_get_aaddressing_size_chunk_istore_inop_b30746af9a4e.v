(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Istore_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b30746af9a4e.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Istore_eq :
  forall dm approx an pc chunk addr args src s,
    transf_instr dm approx an pc (Istore chunk addr args src s) =
    if nmem_contains (snd (an # pc)) (aaddressing (approx # pc) addr args)
         (size_chunk chunk)
    then Istore chunk addr args src s
    else Inop s.
Proof.
  reflexivity.
Qed.

End CoqLoad_b30746af9a4e.
