(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_Rec_inj
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ce0f0c46daf5.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_Rec_inj :
  forall ps (h1 h2 : hlist (fun x : Type => x) ps),
    @Rec ps h1 = @Rec ps h2 ->
    h1 = h2.
Proof.
  intros.
  inversion H.
  reflexivity.
Qed.

End CoqLoad_ce0f0c46daf5.
