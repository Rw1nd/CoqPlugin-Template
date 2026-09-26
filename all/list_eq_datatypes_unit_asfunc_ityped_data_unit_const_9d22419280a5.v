(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Unit
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d22419280a5.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Unit :
  forall ps F,
    @itypeD ps (@Unit ps) F = const (unit : Type).
Proof.
  intros.
  unfold Unit.
  reflexivity.
Qed.

End CoqLoad_9d22419280a5.
