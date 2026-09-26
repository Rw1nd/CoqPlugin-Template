(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_instr_Ibuiltin_builtin_unknown
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0445a9e42167.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_instr_Ibuiltin_builtin_unknown :
  forall dm approx an pc name sg args res s,
    lookup_builtin_function name sg = None ->
    transf_instr dm approx an pc (Ibuiltin (EF_builtin name sg) args res s) =
    Ibuiltin (EF_builtin name sg) args res s.
Proof.
  intros.
  unfold transf_instr; simpl.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_0445a9e42167.
