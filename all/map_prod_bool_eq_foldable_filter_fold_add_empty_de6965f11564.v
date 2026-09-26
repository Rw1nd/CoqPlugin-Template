(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: filter_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_de6965f11564.
Require Import RelationClasses.

Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Monad.

Require Import ExtLib.Structures.Reducible.

Section MapFacts.

Context {K V map : Type}.

Context {R : K -> K -> Prop}.

Context {M : Map K V map}.

Context {MO : MapOk R M}.


(* Extracted target lemma. *)
Lemma filter_unfold :
    forall (F : Reducible.Foldable map (K * V)) (f : K -> V -> bool) (m : map),
      @filter K V map M F f m =
      fold (Foldable:=F)
        (fun k_v acc =>
           let '(k, v) := k_v in
           if f k v then add k v acc else acc)
        empty m.
  Proof.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_de6965f11564.
