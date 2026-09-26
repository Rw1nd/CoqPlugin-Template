(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: pfst_ppair
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_71f427324ec5.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma pfst_ppair
  : forall (T U : Type) (x : T) (y : U), pfst (ppair x y) = x.
Proof.
  reflexivity.
Qed.

End CoqLoad_71f427324ec5.
