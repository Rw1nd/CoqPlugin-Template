(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_75_theories_Core_Decision.v
   Target lemma: decidable_or_closed
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_162cd5eb5f9c.
From Coq.Classes Require Import DecidableClass.

Definition decideP (P : Prop) {D : Decidable P} : {P} + {~ P} :=
  match @Decidable_witness P D as X
        return ((X = true -> P) -> (X = false -> ~ P) -> {P} + {~ P})
  with
  | true => fun pf _ => left (pf eq_refl)
  | false => fun _ pf => right (pf eq_refl)
  end (@Decidable_sound P D) (@Decidable_complete_alt P D).


(* Extracted target lemma. *)
Theorem decidable_or_closed (P Q : Prop) :
  Decidable P -> Decidable Q -> Decidable (P \/ Q).
Proof.
  intros Dp Dq.
  destruct (@decideP P Dp) as [p | np].
  - refine (@Build_Decidable (P \/ Q) true _).
    split.
    + intro H.
      left.
      exact p.
    + intro H.
      reflexivity.
  - destruct (@decideP Q Dq) as [q | nq].
    + refine (@Build_Decidable (P \/ Q) true _).
      split.
      * intro H.
        right.
        exact q.
      * intro H.
        reflexivity.
    + refine (@Build_Decidable (P \/ Q) false _).
      split.
      * intro H.
        discriminate H.
      * intro Hor.
        destruct Hor as [Hp | Hq].
        -- exfalso.
           apply np.
           exact Hp.
        -- exfalso.
           apply nq.
           exact Hq.
Qed.

End CoqLoad_162cd5eb5f9c.
