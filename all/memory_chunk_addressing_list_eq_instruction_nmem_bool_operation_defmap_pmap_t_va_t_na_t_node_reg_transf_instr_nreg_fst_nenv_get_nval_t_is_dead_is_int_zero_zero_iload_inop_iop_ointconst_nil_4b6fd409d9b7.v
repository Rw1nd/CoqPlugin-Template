(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Iload_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4b6fd409d9b7.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Iload_eq :
  forall dm approx an pc chunk addr args dst s,
    transf_instr dm approx an pc (Iload chunk addr args dst s) =
    let ndst := nreg (fst (an # pc)) dst in
    if is_dead ndst
    then Inop s
    else if is_int_zero ndst
         then Iop (Ointconst Int.zero) nil dst s
         else Iload chunk addr args dst s.
Proof.
  reflexivity.
Qed.

End CoqLoad_4b6fd409d9b7.
