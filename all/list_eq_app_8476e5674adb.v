(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_23_theories_Data_LazyList.v
   Target lemma: app_assoc_list
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8476e5674adb.
Require Import Coq.Lists.List.

Require Import Coq.Logic.FunctionalExtensionality.

Import ListNotations.

Set Implicit Arguments.


(* Extracted target lemma. *)
Lemma app_assoc_list :
  forall A (xs ys zs : list A),
    (xs ++ ys) ++ zs = xs ++ (ys ++ zs).
Proof.
  intros A xs ys zs.
  induction xs as [|x xs IH].
  - reflexivity.
  - simpl. rewrite IH. reflexivity.
Qed.

End CoqLoad_8476e5674adb.
