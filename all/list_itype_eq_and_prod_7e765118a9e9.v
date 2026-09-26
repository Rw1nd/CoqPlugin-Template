(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_Prod_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7e765118a9e9.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_Prod_inj :
  forall ps (a1 b1 a2 b2 : itype ps),
    @Prod ps a1 b1 = @Prod ps a2 b2 ->
    a1 = a2 /\ b1 = b2.
Proof.
  intros.
  inversion H.
  auto.
Qed.

End CoqLoad_7e765118a9e9.
