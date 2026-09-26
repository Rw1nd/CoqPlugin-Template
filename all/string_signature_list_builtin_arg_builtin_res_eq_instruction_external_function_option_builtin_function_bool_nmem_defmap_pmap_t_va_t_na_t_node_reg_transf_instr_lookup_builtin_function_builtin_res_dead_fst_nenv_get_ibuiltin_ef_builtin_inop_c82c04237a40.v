(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Ibuiltin_builtin_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c82c04237a40.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Ibuiltin_builtin_eq :
  forall dm approx an pc name sg args res s,
    transf_instr dm approx an pc (Ibuiltin (EF_builtin name sg) args res s) =
    match lookup_builtin_function name sg, builtin_res_dead res (fst (an # pc)) with
    | Some _, true => Inop s
    | _, _ => Ibuiltin (EF_builtin name sg) args res s
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_c82c04237a40.
