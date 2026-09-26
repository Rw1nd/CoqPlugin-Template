(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_38_theories_Generic_Data.v
   Target lemma: generic_itypeD_Pi
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_76052c171696.
Require Import Coq.Lists.List.

Require Import ExtLib.Data.Member.

Require Import ExtLib.Data.HList.

Require Import ExtLib.Generic.Func.

Require Import ExtLib.Generic.Data.


(* Extracted target lemma. *)
Lemma generic_itypeD_Pi :
  forall ps (t : Type) (f : t -> itype ps) F,
    @itypeD ps (@Pi ps t f) F =
    @under _ _ (fun App => forall x' : t, App _ (@itypeD ps (f x') F)).
Proof.
  reflexivity.
Qed.

End CoqLoad_76052c171696.
