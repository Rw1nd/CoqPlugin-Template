(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_76_theories_Tactics_Injection.v
   Target lemma: iff_symmetric
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5011c6ae80c4.
Class Injective (P : Prop) : Type := {
  result : Prop;
  injection : P -> result
}.


(* Extracted target lemma. *)
Lemma iff_symmetric (P Q : Prop) : (P <-> Q) -> (Q <-> P).
Proof.
  intro H.
  split.
  - intro q.
    exact (proj2 H q).
  - intro p.
    exact (proj1 H p).
Qed.

End CoqLoad_5011c6ae80c4.
