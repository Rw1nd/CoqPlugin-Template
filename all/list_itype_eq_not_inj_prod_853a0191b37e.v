(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_Inj_neq_Prod
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_853a0191b37e.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_Inj_neq_Prod :
  forall ps (T : Type) (a b : itype ps),
    @Inj ps T <> @Prod ps a b.
Proof.
  discriminate.
Qed.

End CoqLoad_853a0191b37e.
