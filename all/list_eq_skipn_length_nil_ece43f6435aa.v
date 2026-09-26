(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: skipn_length_self
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_ece43f6435aa.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma skipn_length_self :
  forall A (xs : list A),
    skipn (length xs) xs = [].
Proof.
  intros A xs.
  induction xs as [|x xs IH].
  - reflexivity.
  - simpl. exact IH.
Qed.

End CoqLoad_ece43f6435aa.
