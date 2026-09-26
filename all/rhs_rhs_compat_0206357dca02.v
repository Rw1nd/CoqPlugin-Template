(* Source: extracted_lemmas-gpt/compcert/compcert_24_backend_CSEdomain.v
   Target lemma: rhs_compat_refl
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0206357dca02.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Memory Builtins Globalenvs Events.

From compcert Require Import Op Registers RTL.

From compcert Require Import ValueDomain.

From compcert Require Import CSEdomain.


(* Extracted target lemma. *)
Lemma rhs_compat_refl :
  forall r,
  rhs_compat r r.
Proof.
  intro r.
  destruct r; constructor.
Qed.

End CoqLoad_0206357dca02.
