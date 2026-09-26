(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_48_theories_Structures_Maps.v
   Target lemma: combine_unfold
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_a117868af3bf.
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
Lemma combine_unfold :
    forall (F : Reducible.Foldable map (K * V)) (f : K -> V -> V -> V) (m1 m2 : map),
      combine F f m1 m2 =
      fold (Foldable:=F)
        (fun k_v acc =>
           let '(k, v) := k_v in
           match lookup k acc with
           | None => add k v acc
           | Some v' => add k (f k v v') acc
           end)
        m2 m1.
  Proof.
    reflexivity.
  Qed.

End MapFacts.
End CoqLoad_a117868af3bf.
