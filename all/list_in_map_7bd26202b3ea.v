(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: In_map_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_7bd26202b3ea.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma In_map_list :
  forall A B (f : A -> B) (x : A) (xs : list A),
    In x xs -> In (f x) (map f xs).
Proof.
  intros A B f x xs H.
  induction xs as [|a xs IH].
  - inversion H.
  - simpl in *. destruct H as [H | H].
    + subst. left. reflexivity.
    + right. apply IH. exact H.
Qed.

End CoqLoad_7bd26202b3ea.
