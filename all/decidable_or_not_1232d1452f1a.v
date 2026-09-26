(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_excluded_middle
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1232d1452f1a.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Theorem decidable_excluded_middle (P : Prop) (D : Decidable P) :
  P \/ ~ P.
Proof.
  destruct (@decideP P D) as [p | np].
  - left. exact p.
  - right. exact np.
Qed.

End CoqLoad_1232d1452f1a.
