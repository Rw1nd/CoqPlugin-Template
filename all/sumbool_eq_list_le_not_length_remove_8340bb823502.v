(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: remove_length_le_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8340bb823502.
Require Import Coq.Lists.List.

Require Import Coq.Bool.Bool.

Require Import Coq.Arith.Arith.

Require Import Coq.Relations.Relation_Definitions.

Require Import Coq.Sorting.Permutation.

Require Import Coq.micromega.Lia.

Import ListNotations.

Set Implicit Arguments.

Class Graph (V G : Type) : Type := {
  verticies : G -> list V;
  successors : G -> V -> list V
}.

Section ListLemmas.

Variable A : Type.


(* Extracted target lemma. *)
Lemma remove_length_le_custom :
  forall (dec : forall x y : A, {x = y} + {x <> y}) (x : A) (l : list A),
    length (remove dec x l) <= length l.
Proof.
  intros dec x l.
  induction l as [|a l IH]; simpl.
  - lia.
  - destruct (dec x a); simpl; lia.
Qed.

End ListLemmas.
End CoqLoad_8340bb823502.
