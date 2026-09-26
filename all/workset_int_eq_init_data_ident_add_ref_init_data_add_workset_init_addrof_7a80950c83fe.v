(* Source: extracted_lemmas-gpt/compcert/compcert_55_backend_Unusedglob.v
   Target lemma: add_ref_init_data_addrof
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7a80950c83fe.
From Coq Require Import FSets.

From compcert Require Import Coqlib Maps Ordered Iteration Errors.

From compcert Require Import AST Linking.

From compcert Require Import Op Registers RTL.

Require Import Coq.Lists.List.

From compcert Require Import Unusedglob.

Definition workset_invariant (w : workset) : Prop :=
  forall id, List.In id (w_todo w) -> IS.In id (w_seen w).


(* Extracted target lemma. *)
Lemma add_ref_init_data_addrof :
  forall w id ofs,
    add_ref_init_data w (Init_addrof id ofs) = add_workset id w.
Proof.
  reflexivity.
Qed.

End CoqLoad_7a80950c83fe.
