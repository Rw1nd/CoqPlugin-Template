(* Source: extracted_lemmas-gpt/compcert/compcert_50_backend_Linearize.v
   Target lemma: linz_linearize_body_app
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_6338e2e9241f.
From Coq Require Import FSets FSetAVL.

From compcert Require Import Coqlib Maps Ordered Errors Lattice Kildall.

From compcert Require Import AST Op Locations LTL Linear.

From compcert Require Import Linearize.

From Coq Require Import List String.

Import Linearize.

Import ListNotations.

Definition linz_linear_is_label (i : Linear.instruction) : bool :=
  match i with
  | Linear.Llabel _ => true
  | _ => false
  end.

Lemma linz_linearize_body_cons :
  forall f pc enum,
    linearize_body f (pc :: enum) =
    linearize_node f pc (linearize_body f enum).
Proof.
  intros f pc enum.
  unfold linearize_body.
  (* Coq 9+/Stdlib 修改了 `list_fold_right_eq` 的参数命名；直接使用默认参数实例化即可。 *)
  rewrite list_fold_right_eq.
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma linz_linearize_body_app :
  forall f l1 l2,
    linearize_body f (l1 ++ l2) =
    list_fold_right (linearize_node f) l1 (linearize_body f l2).
Proof.
  intros f l1.
  induction l1 as [|a l1 IH]; intros l2.
  - unfold linearize_body.
    simpl.
    reflexivity.
  - simpl.
    rewrite linz_linearize_body_cons.
    rewrite list_fold_right_eq.
    rewrite IH.
    reflexivity.
Qed.

End CoqLoad_6338e2e9241f.
