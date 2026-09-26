(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_and_map_instances
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_9d838986d6cd.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_and_map_instances (P Q : Prop)
  (injP : Injective P) (injQ : Injective Q) : Injective (P /\ Q).
Proof.
  refine {| result := injP.(result) /\ injQ.(result) |}.
  intro HPQ.
  destruct HPQ as [p q].
  split.
  - exact (injP.(injection) p).
  - exact (injQ.(injection) q).
Qed.

End CoqLoad_9d838986d6cd.
