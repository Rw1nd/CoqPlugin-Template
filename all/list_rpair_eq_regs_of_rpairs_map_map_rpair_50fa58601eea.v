(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_regs_of_rpairs_map_rpair
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_50fa58601eea.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.


(* Extracted target lemma. *)
Lemma user_regs_of_rpairs_map_rpair :
  forall (A B: Type) (f: A -> B) (l: list (rpair A)),
  regs_of_rpairs (List.map (map_rpair f) l) = List.map f (regs_of_rpairs l).
Proof.
  induction l as [|rp l IH]; simpl.
  - reflexivity.
  - destruct rp; simpl; rewrite IH; reflexivity.
Qed.

End CoqLoad_50fa58601eea.
