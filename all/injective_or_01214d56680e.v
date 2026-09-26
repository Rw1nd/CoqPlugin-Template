(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_map
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_01214d56680e.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_map (P Q R S : Prop) :
  (P -> Q) -> (R -> S) -> Injective (P \/ R).
Proof.
  intros HPQ HRS.
  refine {| result := Q \/ S |}.
  intro HPR.
  destruct HPR as [p | r].
  - left.
    exact (HPQ p).
  - right.
    exact (HRS r).
Qed.

End CoqLoad_01214d56680e.
