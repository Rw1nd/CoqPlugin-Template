(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_function_some
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_2e8e59ffdc44.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transf_function_some :
  forall dm rm f an,
    analyze f dm (ValueAnalysis.analyze rm f) = Some an ->
    transf_function dm rm f =
    OK
      {|
        fn_sig := fn_sig f;
        fn_params := fn_params f;
        fn_stacksize := fn_stacksize f;
        fn_code := PTree.map (transf_instr dm (ValueAnalysis.analyze rm f) an) (fn_code f);
        fn_entrypoint := fn_entrypoint f
      |}.
Proof.
  intros.
  unfold transf_function.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_2e8e59ffdc44.
