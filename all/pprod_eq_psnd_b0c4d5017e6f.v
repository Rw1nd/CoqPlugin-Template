(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: pprod_eq_snd
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_b0c4d5017e6f.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma pprod_eq_snd
  : forall (T U : Type) (p1 p2 : pprod T U),
    p1 = p2 ->
    psnd p1 = psnd p2.
Proof.
  intros T U p1 p2 H.
  subst.
  reflexivity.
Qed.

End CoqLoad_b0c4d5017e6f.
