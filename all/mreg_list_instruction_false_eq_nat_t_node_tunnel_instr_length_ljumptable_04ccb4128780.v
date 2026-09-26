(* Source: extracted_lemmas-gpt/compcert/compcert_10_backend_Tunneling.v
   Target lemma: tunnel_instr_jumptable_length
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_04ccb4128780.
From Coq Require Import FunInd.

From compcert Require Import Coqlib Maps UnionFind.

From compcert Require Import AST.

From compcert Require Import LTL.

From compcert Require Import Tunneling.


(* Extracted target lemma. *)
Lemma tunnel_instr_jumptable_length :
  forall u arg tbl,
    match tunnel_instr u (Ljumptable arg tbl) with
    | Ljumptable _ tbl' => List.length tbl' = List.length tbl
    | _ => False
    end.
Proof.
  intros u arg tbl.
  simpl.
  induction tbl as [|x tl IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_04ccb4128780.
