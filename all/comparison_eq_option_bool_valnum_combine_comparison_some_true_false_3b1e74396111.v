(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: combine_comparison_eq
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_3b1e74396111.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma combine_comparison_eq :
  forall c x,
  combine_comparison c x x =
  Some
    match c with
    | Ceq | Cle | Cge => true
    | Cne | Clt | Cgt => false
    end.
Proof.
  intros c x.
  unfold combine_comparison, eq_valnum.
  destruct (peq x x) as [_|Hneq].
  - reflexivity.
  - exfalso; apply Hneq; reflexivity.
Qed.

End CoqLoad_3b1e74396111.
