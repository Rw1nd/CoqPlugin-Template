(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_eval_to_op_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_70e5cf5cedf6.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_eval_to_op_inv :
  forall valu ge sp m op vl v,
  rhs_eval_to valu ge sp m (Op op vl) v ->
  eval_operation ge sp op (map valu vl) m = Some v.
Proof.
  intros valu ge sp m op vl v H.
  inversion H; subst.
  assumption.
Qed.

End CoqLoad_70e5cf5cedf6.
