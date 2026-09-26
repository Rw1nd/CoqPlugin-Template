(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: psnd_ppair
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_61db6d9e19d4.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma psnd_ppair
  : forall (T U : Type) (x : T) (y : U), psnd (ppair x y) = y.
Proof.
  reflexivity.
Qed.

End CoqLoad_61db6d9e19d4.
