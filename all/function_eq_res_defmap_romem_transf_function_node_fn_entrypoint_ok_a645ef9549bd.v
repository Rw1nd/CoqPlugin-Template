(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transf_function_preserves_entrypoint
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a645ef9549bd.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.

Lemma transf_function_ok_inv :
  forall dm rm f tf,
    transf_function dm rm f = OK tf ->
    exists an,
      analyze f dm (ValueAnalysis.analyze rm f) = Some an /\
      tf =
      {|
        fn_sig := fn_sig f;
        fn_params := fn_params f;
        fn_stacksize := fn_stacksize f;
        fn_code := PTree.map (transf_instr dm (ValueAnalysis.analyze rm f) an) (fn_code f);
        fn_entrypoint := fn_entrypoint f
      |}.
Proof.
  intros dm rm f tf H.
  unfold transf_function in H.
  destruct (analyze f dm (ValueAnalysis.analyze rm f)) as [an|] eqn:Han;
    simpl in H.
  - inversion H; subst.
    exists an.
    split; auto.
  - discriminate.
Qed.


(* Extracted target lemma. *)
Lemma transf_function_preserves_entrypoint :
  forall dm rm f tf,
    transf_function dm rm f = OK tf ->
    fn_entrypoint tf = fn_entrypoint f.
Proof.
  intros.
  apply transf_function_ok_inv in H.
  destruct H as [an [Han Htf]].
  subst.
  reflexivity.
Qed.

End CoqLoad_a645ef9549bd.
