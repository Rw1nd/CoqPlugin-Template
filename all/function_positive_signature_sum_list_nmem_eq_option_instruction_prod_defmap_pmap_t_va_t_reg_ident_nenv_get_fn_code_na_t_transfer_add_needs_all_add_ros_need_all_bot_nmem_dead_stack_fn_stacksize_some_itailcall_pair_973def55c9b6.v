(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Itailcall
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_973def55c9b6.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Itailcall :
  forall f dm approx pc sig ros args ne nm,
    (fn_code f) ! pc = Some (Itailcall sig ros args) ->
    transfer f dm approx pc (ne, nm) =
    (add_needs_all args (add_ros_need_all ros NE.bot),
     nmem_dead_stack (fn_stacksize f)).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_973def55c9b6.
