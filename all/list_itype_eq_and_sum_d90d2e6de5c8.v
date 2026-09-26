(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_Sum_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d90d2e6de5c8.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_Sum_inj :
  forall ps (a1 b1 a2 b2 : itype ps),
    @Sum ps a1 b1 = @Sum ps a2 b2 ->
    a1 = a2 /\ b1 = b2.
Proof.
  intros.
  inversion H.
  auto.
Qed.

End CoqLoad_d90d2e6de5c8.
