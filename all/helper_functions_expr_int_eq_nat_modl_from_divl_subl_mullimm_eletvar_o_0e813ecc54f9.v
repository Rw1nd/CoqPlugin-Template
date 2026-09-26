(* Source: extracted_lemmas-gpt/compcert/compcert_4_backend_SelectDiv.v
   Target lemma: selectop_modl_from_divl_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0e813ecc54f9.
From compcert Require Import Coqlib.

From compcert Require Import Compopts.

From compcert Require Import AST Integers Floats.

From compcert Require Import Op CminorSel SelectOp SplitLong SelectLong SelectDiv.

Local Open Scope cminorsel_scope.


(* Extracted target lemma. *)
Lemma selectop_modl_from_divl_eq:
  forall {hf: helper_functions} equo n,
    modl_from_divl equo n =
    subl (Eletvar O) (mullimm n equo).
Proof.
  reflexivity.
Qed.

End CoqLoad_0e813ecc54f9.
