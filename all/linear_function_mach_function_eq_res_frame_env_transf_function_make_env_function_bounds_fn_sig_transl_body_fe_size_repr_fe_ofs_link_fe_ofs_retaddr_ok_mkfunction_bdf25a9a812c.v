(* Source: extracted_lemmas-gpt/compcert/compcert_21_backend_Stacking.v
   Target lemma: transf_function_ok_result
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_bdf25a9a812c.
From compcert Require Import Coqlib Errors.

From compcert Require Import Integers AST.

From compcert Require Import Op Locations Linear Mach.

From compcert Require Import Bounds Conventions Stacklayout Lineartyping.

From compcert.backend Require Import Stacking.

Require Import List Lia.

Import ListNotations.

Local Open Scope Z_scope.


(* Extracted target lemma. *)
Lemma transf_function_ok_result :
  forall f tf,
    transf_function f = OK tf ->
    tf =
    let fe := make_env (function_bounds f) in
    Mach.mkfunction (Linear.fn_sig f) (transl_body f fe)
      (fe_size fe)
      (Ptrofs.repr (fe_ofs_link fe))
      (Ptrofs.repr (fe_ofs_retaddr fe)).
Proof.
  intros f tf H.
  unfold transf_function in H.
  remember (make_env (function_bounds f)) as fe eqn:Hfe.
  destruct (negb (wt_function f)) eqn:Hn; simpl in H; try discriminate.
  destruct (zlt Ptrofs.max_unsigned (fe_size fe)) eqn:Hz; simpl in H; try discriminate.
  inversion H; subst.
  reflexivity.
Qed.

End CoqLoad_bdf25a9a812c.
