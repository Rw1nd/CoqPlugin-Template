(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: Injective_or_elim_instances
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1d00cba86709.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma Injective_or_elim_instances (P Q R : Prop)
  (injP : Injective P) (injQ : Injective Q) :
  (injP.(result) -> R) -> (injQ.(result) -> R) -> Injective (P \/ Q).
Proof.
  intros HPR HQR.
  refine {| result := R |}.
  intro HPQ.
  destruct HPQ as [p | q].
  - exact (HPR (injP.(injection) p)).
  - exact (HQR (injQ.(injection) q)).
Qed.

End CoqLoad_1d00cba86709.
