(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_get_set_vundef_same
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_8a91e765b726.
From Coq Require Import OrderedType.

From compcert Require Import Coqlib Maps Ordered AST Values.

From compcert Require Export Machregs.

From compcert Require Import Locations.

Require Import List ZArith Lia.

Definition getpair := Locmap.getpair.

Definition setpair := Locmap.setpair.

Definition setres := Locmap.setres.

Import ListNotations.

Open Scope Z_scope.

Lemma val_load_result_Vundef :
  forall chunk, Val.load_result chunk Vundef = Vundef.
Proof.
  intros chunk; destruct chunk; reflexivity.
Qed.

Lemma locmap_get_set_same :
  forall l v m,
    Locmap.get l (Locmap.set l v m) =
    match l with
    | R _ => v
    | S _ _ ty => Val.load_result (chunk_of_type ty) v
    end.
Proof.
  intros l v m.
  unfold Locmap.get, Locmap.set.
  destruct (Loc.eq l l) as [E | NE].
  - destruct l; reflexivity.
  - exfalso; apply NE; reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma locmap_get_set_vundef_same :
  forall l m,
    Locmap.get l (Locmap.set l Vundef m) = Vundef.
Proof.
  intros l m.
  rewrite locmap_get_set_same.
  destruct l; simpl.
  - reflexivity.
  - apply val_load_result_Vundef.
Qed.

End CoqLoad_8a91e765b726.
