(* Source: extracted_lemmas-gpt/compcert/compcert_39_backend_LTL.v
   Target lemma: ltl_undef_regs_in
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9cbcd0814766.
From compcert Require Import Coqlib Maps.

From compcert Require Import AST Integers Values Events Memory Globalenvs Smallstep.

From compcert Require Import Op Locations Conventions.

Require Import List.

From compcert Require Import LTL.

Import ListNotations.

Lemma ltl_mreg_eq_dec:
  forall (r1 r2: mreg), {r1 = r2} + {r1 <> r2}.
Proof.
  decide equality.
Qed.


(* Extracted target lemma. *)
Lemma ltl_undef_regs_in:
  forall rl rs r,
    In r rl ->
    undef_regs rl rs (R r) = Vundef.
Proof.
  induction rl as [|a rl IH]; simpl; intros rs r Hin.
  - contradiction.
  - destruct (ltl_mreg_eq_dec r a) as [Heq | Hneq].
    + subst r.
      rewrite Locmap.gss.
      reflexivity.
    + rewrite Locmap.gso.
      * apply IH.
        destruct Hin as [Hin | Hin].
        { exfalso; apply Hneq; symmetry; exact Hin. }
        exact Hin.
      * intro HeqLoc.
        apply Hneq.
        inversion HeqLoc.
        reflexivity.
Qed.

End CoqLoad_9cbcd0814766.
