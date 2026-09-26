(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: ppair_eta
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_832b2ebdc626.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma ppair_eta
  : forall (T U : Type) (p : pprod T U), ppair (pfst p) (psnd p) = p.
Proof.
  intros T U [x y].
  reflexivity.
Qed.

End CoqLoad_832b2ebdc626.
