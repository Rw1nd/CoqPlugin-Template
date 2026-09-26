(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_65_theories_Data_PPair.v
   Target lemma: pprod_eq_fst
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1f579565f288.
Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Injection.

Require Import ExtLib.Data.PPair.

Require Import Coq.Bool.Bool.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma pprod_eq_fst
  : forall (T U : Type) (p1 p2 : pprod T U),
    p1 = p2 ->
    pfst p1 = pfst p2.
Proof.
  intros T U p1 p2 H.
  subst.
  reflexivity.
Qed.

End CoqLoad_1f579565f288.
