(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_eval_to_load_inv
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_080fcc853a49.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_eval_to_load_inv :
  forall valu ge sp m chunk addr vl p v,
  rhs_eval_to valu ge sp m (Load chunk addr vl p) v ->
  exists a,
    eval_addressing ge sp addr (map valu vl) = Some a /\
    Mem.loadv chunk m a = Some v.
Proof.
  intros valu ge sp m chunk addr vl p v H.
  inversion H; subst.
  exists a.
  split; assumption.
Qed.

End CoqLoad_080fcc853a49.
