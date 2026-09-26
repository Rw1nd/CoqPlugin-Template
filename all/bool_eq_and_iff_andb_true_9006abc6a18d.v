(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: andb_eq_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9006abc6a18d.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma andb_eq_true_iff
  : forall a b : bool, a && b = true <-> a = true /\ b = true.
Proof.
  intros a b.
  apply andb_true_iff.
Qed.

End CoqLoad_9006abc6a18d.
