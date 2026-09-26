(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Iop_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2e4d2cdca912.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Iop_eq :
  forall dm approx an pc op args res s,
    transf_instr dm approx an pc (Iop op args res s) =
    let nres := nreg (fst (an # pc)) res in
    if is_dead nres
    then Inop s
    else
      if is_int_zero nres
      then Iop (Ointconst Int.zero) nil res s
      else
        if operation_is_redundant op nres
        then
          match args with
          | arg :: _ => Iop Omove (arg :: nil) res s
          | nil => Iop op args res s
          end
        else Iop op args res s.
Proof.
  reflexivity.
Qed.

End CoqLoad_2e4d2cdca912.
