(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_9_theories_Data_Map_FMapPositive.v
   Target lemma: user_pmap_insert_comm
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_5b77ba47ebcf.
Require Import ExtLib.Structures.Maps.

Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Data.Option.

Require Import ExtLib.Data.Positive.

Require Import ExtLib.Tactics.Cases.

Require Import ExtLib.Data.Map.FMapPositive.

Require Import Coq.PArith.PArith.

Require Import Coq.Lists.List.

Import ListNotations.

Set Implicit Arguments.

Lemma user_positive_eq_dec :
  forall p q : positive, {p = q} + {p <> q}.
Proof.
  decide equality.
Defined.

Definition user_pmap_equiv {T : Type} (m1 m2 : pmap T) : Prop :=
  forall p : positive, pmap_lookup p m1 = pmap_lookup p m2.

Lemma user_pmap_lookup_insert_eq :
  forall (T : Type) (p : positive) (v : T) (m : pmap T),
    pmap_lookup p (pmap_insert p v m) = Some v.
Proof.
  induction p; intros v m; simpl; auto.
Qed.

Lemma user_pmap_lookup_insert_neq :
  forall (T : Type) (p q : positive) (v : T) (m : pmap T),
    p <> q ->
    pmap_lookup q (pmap_insert p v m) = pmap_lookup q m.
Proof.
  intros T p q v m Hneq.
  (* Reuse ExtLib's lookup/insert inequality lemma (coq9-compatible). *)
  exact (@pmap_lookup_insert_neq T m p v q Hneq v).
Qed.


(* Extracted target lemma. *)
Lemma user_pmap_insert_comm :
  forall (T : Type) (p q : positive) (v1 v2 : T) (m : pmap T),
    p <> q ->
    user_pmap_equiv
      (pmap_insert p v1 (pmap_insert q v2 m))
      (pmap_insert q v2 (pmap_insert p v1 m)).
Proof.
  intros T p q v1 v2 m Hpq r.
  destruct (user_positive_eq_dec p r) as [Hpr | Hpr].
  - subst r.
    rewrite user_pmap_lookup_insert_eq.
    rewrite user_pmap_lookup_insert_neq.
    + rewrite user_pmap_lookup_insert_eq.
      reflexivity.
    + intro H.
      apply Hpq.
      symmetry.
      exact H.
  - destruct (user_positive_eq_dec q r) as [Hqr | Hqr].
    + subst r.
      rewrite user_pmap_lookup_insert_neq.
      * rewrite user_pmap_lookup_insert_eq.
        rewrite user_pmap_lookup_insert_eq.
        reflexivity.
      * exact Hpq.
    + repeat rewrite user_pmap_lookup_insert_neq by assumption.
      reflexivity.
Qed.

End CoqLoad_5b77ba47ebcf.
