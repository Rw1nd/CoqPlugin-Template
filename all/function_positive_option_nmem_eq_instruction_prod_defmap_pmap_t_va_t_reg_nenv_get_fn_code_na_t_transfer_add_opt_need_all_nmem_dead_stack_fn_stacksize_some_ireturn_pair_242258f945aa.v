(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Ireturn
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_242258f945aa.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Ireturn :
  forall f dm approx pc optarg ne nm,
    (fn_code f) ! pc = Some (Ireturn optarg) ->
    transfer f dm approx pc (ne, nm) =
    (add_opt_need_all optarg ne, nmem_dead_stack (fn_stacksize f)).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_242258f945aa.
