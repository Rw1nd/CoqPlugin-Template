(* Source: extracted_lemmas-gpt/compcert/compcert_45_backend_Deadcode.v
   Target lemma: transfer_Ijumptable
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_fcad78e67eea.
From compcert Require Import Coqlib Maps Errors Integers Floats Lattice Kildall.

From compcert Require Import AST Linking Builtins.

From compcert Require Import Memory Registers Op RTL.

From compcert Require Import ValueDomain ValueAnalysis NeedDomain NeedOp.

From compcert Require Import Deadcode.


(* Extracted target lemma. *)
Lemma transfer_Ijumptable :
  forall f dm approx pc arg tbl ne nm,
    (fn_code f) ! pc = Some (Ijumptable arg tbl) ->
    transfer f dm approx pc (ne, nm) = (add_need_all arg ne, nm).
Proof.
  intros.
  unfold transfer.
  rewrite H.
  reflexivity.
Qed.

End CoqLoad_fcad78e67eea.
