(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_map_instances
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5f77fda60cbe.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_map_instances (P Q : Prop)
  (injP : Injective P) (injQ : Injective Q) : Injective (P \/ Q).
Proof.
  refine {| result := injP.(result) \/ injQ.(result) |}.
  intro HPQ.
  destruct HPQ as [p | q].
  - left.
    exact (injP.(injection) p).
  - right.
    exact (injQ.(injection) q).
Qed.

End CoqLoad_5f77fda60cbe.
