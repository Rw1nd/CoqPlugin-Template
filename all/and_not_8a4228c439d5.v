(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: prop_not_both
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a4228c439d5.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Lemma prop_not_both (P : Prop) :
  ~ (P /\ ~ P).
Proof.
  intros [Hp Hnp].
  apply Hnp.
  exact Hp.
Qed.

End CoqLoad_8a4228c439d5.
