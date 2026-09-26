(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_12_theories_Data_Graph_Graph.v
   Target lemma: remove_length_lt_custom
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_0da8acefbba4.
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

Lemma remove_length_le_custom :
  forall (dec : forall x y : A, {x = y} + {x <> y}) (x : A) (l : list A),
    length (remove dec x l) <= length l.
Proof.
  intros dec x l.
  induction l as [|a l IH]; simpl.
  - lia.
  - destruct (dec x a); simpl; lia.
Qed.


(* Extracted target lemma. *)
Lemma remove_length_lt_custom :
  forall (dec : forall x y : A, {x = y} + {x <> y}) (x : A) (l : list A),
    NoDup l ->
    In x l ->
    length (remove dec x l) < length l.
Proof.
  intros dec x l Hnd HIn.
  induction l as [|a l IH]; simpl in *.
  - contradiction.
  - inversion Hnd as [|a' l' Hnotin Hnd']; subst.
    destruct HIn as [Hx | HIn].
    + subst a.
      destruct (dec x x) as [_ | Hneq].
      * assert (length (remove dec x l) <= length l).
        { apply remove_length_le_custom. }
        lia.
      * contradiction Hneq. reflexivity.
    + destruct (dec x a) as [Heq | Hneq].
      * subst a. contradiction.
      * simpl. specialize (IH Hnd' HIn). lia.
Qed.

End ListLemmas.
End CoqLoad_0da8acefbba4.
