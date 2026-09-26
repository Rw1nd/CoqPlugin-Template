(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: iff_transitive
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_53dc913e336a.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma iff_transitive (P Q R : Prop) : (P <-> Q) -> (Q <-> R) -> (P <-> R).
Proof.
  intros HPQ HQR.
  split.
  - intro p.
    exact (proj1 HQR (proj1 HPQ p)).
  - intro r.
    exact (proj2 HPQ (proj2 HQR r)).
Qed.

End CoqLoad_53dc913e336a.
