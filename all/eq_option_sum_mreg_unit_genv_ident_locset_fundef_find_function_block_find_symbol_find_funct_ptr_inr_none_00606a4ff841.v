(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_find_function_inr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_00606a4ff841.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.


(* Extracted target lemma. *)
Lemma ltl_find_function_inr:
  forall ge symb rs,
    find_function ge (inr symb) rs =
    match Genv.find_symbol ge symb with
    | None => None
    | Some b => Genv.find_funct_ptr ge b
    end.
Proof.
  reflexivity.
Qed.

End CoqLoad_00606a4ff841.
