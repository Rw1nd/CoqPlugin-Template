(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_and_intro
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d77d60ab5917.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_and_intro (P Q R : Prop) :
  (P -> Q) -> (P -> R) -> Injective P.
Proof.
  intros HPQ HPR.
  refine {| result := Q /\ R |}.
  intro p.
  split.
  - exact (HPQ p).
  - exact (HPR p).
Qed.

End CoqLoad_d77d60ab5917.
