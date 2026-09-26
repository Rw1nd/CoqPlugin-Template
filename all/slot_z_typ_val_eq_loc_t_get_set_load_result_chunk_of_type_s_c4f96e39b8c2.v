(* Source: extracted_lemmas-gpt/compcert/compcert_49_backend_Locations.v
   Target lemma: locmap_get_set_same_stack
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_c4f96e39b8c2.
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
Lemma locmap_get_set_same_stack :
  forall sl ofs ty v m,
    Locmap.get (S sl ofs ty) (Locmap.set (S sl ofs ty) v m) =
    Val.load_result (chunk_of_type ty) v.
Proof.
  intros.
  rewrite locmap_get_set_same.
  reflexivity.
Qed.

End CoqLoad_c4f96e39b8c2.
