(* Source: extracted_lemmas-gpt/compcert/compcert_34_backend_Linear.v
   Target lemma: Linear_find_function_inr
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d3275c42d5a1.
From compcert Require Import Coqlib.

From compcert Require Import AST Integers Values Memory Events Globalenvs Smallstep.

From compcert Require Import Op Locations LTL Conventions.

From compcert Require Import Linear.


(* Extracted target lemma. *)
Lemma Linear_find_function_inr :
  forall (ge : Linear.genv) id rs,
    Linear.find_function ge (inr id) rs =
    match Genv.find_symbol ge id with
    | Some b => Genv.find_funct_ptr ge b
    | None => None
    end.
Proof.
  intros. reflexivity.
Qed.

End CoqLoad_d3275c42d5a1.
