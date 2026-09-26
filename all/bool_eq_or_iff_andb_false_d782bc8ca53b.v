(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: andb_eq_false_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d782bc8ca53b.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma andb_eq_false_iff
  : forall a b : bool, a && b = false <-> a = false \/ b = false.
Proof.
  intros a b.
  apply andb_false_iff.
Qed.

End CoqLoad_d782bc8ca53b.
