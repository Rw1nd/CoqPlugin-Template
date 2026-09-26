(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_function_error_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c2cbee507b8d.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_function_error_inv :
  forall dm rm f err,
    transf_function dm rm f = Error err ->
    analyze f dm (ValueAnalysis.analyze rm f) = None.
Proof.
  intros dm rm f err H.
  unfold transf_function in H.
  destruct (analyze f dm (ValueAnalysis.analyze rm f)) as [an|] eqn:Han;
    simpl in H.
  - discriminate.
  - reflexivity.
Qed.

End CoqLoad_c2cbee507b8d.
