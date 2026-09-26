(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_Sum_neq_Prod
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_4f4392a865ac.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_Sum_neq_Prod :
  forall ps (a b c d : itype ps),
    @Sum ps a b <> @Prod ps c d.
Proof.
  discriminate.
Qed.

End CoqLoad_4f4392a865ac.
