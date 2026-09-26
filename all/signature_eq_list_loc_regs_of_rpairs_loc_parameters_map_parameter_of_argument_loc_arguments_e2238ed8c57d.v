(* Source: extracted_lemmas-gpt/compcert/compcert_53_backend_Conventions.v
   Target lemma: user_regs_of_rpairs_loc_parameters
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_e2238ed8c57d.
From compcert Require Import Coqlib.

From compcert Require Import AST.

From compcert Require Import Locations.

From compcert Require Export Conventions.

Require Import List.

Lemma user_regs_of_rpairs_map_rpair :
  forall (A B: Type) (f: A -> B) (l: list (rpair A)),
  regs_of_rpairs (List.map (map_rpair f) l) = List.map f (regs_of_rpairs l).
Proof.
  induction l as [|rp l IH]; simpl.
  - reflexivity.
  - destruct rp; simpl; rewrite IH; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma user_regs_of_rpairs_loc_parameters :
  forall s,
  regs_of_rpairs (loc_parameters s) =
  List.map parameter_of_argument (regs_of_rpairs (loc_arguments s)).
Proof.
  intro s.
  unfold loc_parameters.
  apply user_regs_of_rpairs_map_rpair.
Qed.

End CoqLoad_e2238ed8c57d.
