(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Icall_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_60c91cba779f.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Icall_eq :
  forall dm approx an pc sig ros args res s,
    transf_instr dm approx an pc (Icall sig ros args res s) =
    match is_known_runtime_function dm ros with
    | None => Icall sig ros args res s
    | Some _ =>
        let nres := nreg (fst (an # pc)) res in
        if is_dead nres then Inop s else Icall sig ros args res s
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_60c91cba779f.
