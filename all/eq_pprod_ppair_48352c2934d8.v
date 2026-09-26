(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: ppair_inj_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_48352c2934d8.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma ppair_inj_fst
  : forall (T U : Type) (x1 x2 : T) (y1 y2 : U),
    ppair x1 y1 = ppair x2 y2 ->
    x1 = x2.
Proof.
  intros T U x1 x2 y1 y2 H.
  now inversion H.
Qed.

End CoqLoad_48352c2934d8.
