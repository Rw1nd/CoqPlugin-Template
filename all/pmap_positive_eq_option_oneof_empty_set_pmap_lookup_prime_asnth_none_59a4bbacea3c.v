(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_50_theories_Data_SumN.v
   Target lemma: asNth_absent
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_59a4bbacea3c.
From Stdlib Require Import PArith.

Require Import ExtLib.Data.Map.FMapPositive.

Require Import ExtLib.Data.Eq.

Require Import ExtLib.Tactics.Injection.

From Stdlib Require Import PArith.

Fixpoint pmap_lookup' (ts : pmap Type) (p : positive) : option Type :=
  match p with
  | xH => pmap_here ts
  | xI p => pmap_lookup' (pmap_right ts) p
  | xO p => pmap_lookup' (pmap_left ts) p
  end.

Fixpoint pmap_lookup'_Empty (p : positive) : pmap_lookup' Empty p = None :=
  match p with
  | xH => eq_refl
  | xO p => pmap_lookup'_Empty p
  | xI p => pmap_lookup'_Empty p
  end.

Record OneOf (ts : pmap Type) : Type :=
  mkOneOf
    { index : positive;
      value :
        match pmap_lookup' ts index with
        | None => Empty_set
        | Some T => T
        end }.

Fixpoint asNth' {ts : pmap Type} (p p' : positive) :
  match pmap_lookup' ts p' with
  | None => Empty_set
  | Some T => T
  end ->
  option
    match pmap_lookup' ts p with
    | None => Empty_set
    | Some T => T
    end :=
  match
    p as p0, p' as p1
    return
      (match pmap_lookup' ts p1 with
       | None => Empty_set
       | Some T => T
       end ->
       option
         match pmap_lookup' ts p0 with
         | None => Empty_set
         | Some T => T
         end)
  with
  | xH, xH => Some
  | xI p, xI p' => asNth' p p'
  | xO p, xO p' => asNth' p p'
  | _, _ => fun _ => None
  end.

Definition asNth {ts : pmap Type} (p : positive) (oe : OneOf ts) :
  option
    match pmap_lookup' ts p with
    | None => Empty_set
    | Some T => T
    end :=
  match oe with
  | mkOneOf _ p' v => @asNth' ts p p' v
  end.

Definition OutOf {ts} {T : Type} (n : positive)
  (pf : pmap_lookup' ts n = Some T) : OneOf ts -> option T :=
  match
    pf in (_ = X)
    return
      (OneOf ts ->
       option
         match X with
         | None => Empty_set
         | Some T => T
         end)
  with
  | eq_refl => @asNth ts n
  end.

Definition Into {ts} {T : Type} (n : positive)
  (pf : pmap_lookup' ts n = Some T) : T -> OneOf ts :=
  match
    pf in (_ = X)
    return
      (match X with
       | Some T => T
       | None => Empty_set
       end -> OneOf ts)
  with
  | eq_refl => @mkOneOf ts n
  end.

Definition OneOf_Empty (f : OneOf Empty) : False.
Proof.
  destruct f as [i v].
  rewrite (pmap_lookup'_Empty i) in v.
  destruct v.
Defined.

Fixpoint pmap_elim {T : Type} (F : T -> Type) (R : Type) (ts : pmap T) : Type :=
  match ts with
  | Empty => R
  | Branch None l r => pmap_elim F (pmap_elim F R r) l
  | Branch (Some x) l r => F x -> pmap_elim F (pmap_elim F R r) l
  end.

Arguments mkOneOf {ts} _ _.

Arguments index {ts} _.

Arguments value {ts} _.

Arguments asNth' {ts} _ _ _.

Arguments asNth {ts} _ _.

Arguments OutOf {ts T} _ _ _.

Arguments Into {ts T} _ _ _.

Arguments pmap_elim {T} _ _ _.

Lemma OneOf_lookup_Some :
  forall (ts : pmap Type) (e : OneOf ts),
    exists T : Type, pmap_lookup' ts (index e) = Some T.
Proof.
  intros ts [i v].
  simpl in *.
  destruct (pmap_lookup' ts i) as [T|] eqn:H.
  - exists T.
    reflexivity.
  - destruct v.
Qed.

Lemma OneOf_index_not_None :
  forall (ts : pmap Type) (e : OneOf ts),
    pmap_lookup' ts (index e) <> None.
Proof.
  intros ts e H.
  destruct (OneOf_lookup_Some ts e) as [T HT].
  rewrite H in HT.
  discriminate HT.
Qed.

Lemma asNth'_Some_eq :
  forall (ts : pmap Type) (p q : positive)
         (vq :
            match pmap_lookup' ts q with
            | None => Empty_set
            | Some T => T
            end)
         (vp :
            match pmap_lookup' ts p with
            | None => Empty_set
            | Some T => T
            end),
    asNth' p q vq = Some vp ->
    p = q.
Proof.
  intros ts p.
  revert ts.
  induction p as [p IHp | p IHp | ]; intros ts q vq vp H.
  - destruct q as [q|q|].
    + simpl in H.
      f_equal.
      eapply IHp.
      exact H.
    + simpl in H.
      discriminate H.
    + simpl in H.
      discriminate H.
  - destruct q as [q|q|].
    + simpl in H.
      discriminate H.
    + simpl in H.
      f_equal.
      eapply IHp.
      exact H.
    + simpl in H.
      discriminate H.
  - destruct q as [q|q|].
    + simpl in H.
      discriminate H.
    + simpl in H.
      discriminate H.
    + simpl in H.
      inversion H.
      reflexivity.
Qed.

Lemma asNth_Some_index :
  forall (ts : pmap Type) (p : positive) (e : OneOf ts)
         (v :
            match pmap_lookup' ts p with
            | None => Empty_set
            | Some T => T
            end),
    asNth p e = Some v ->
    index e = p.
Proof.
  intros ts p [i iv] v H.
  simpl in H.
  simpl.
  symmetry.
  eapply asNth'_Some_eq.
  exact H.
Qed.


(* Extracted target lemma. *)
Lemma asNth_absent :
  forall (ts : pmap Type) (p : positive)
         (H : pmap_lookup' ts p = None) (e : OneOf ts),
    asNth p e = None.
Proof.
  intros ts p H e.
  destruct (asNth p e) as [v|] eqn:Ha.
  - pose proof (asNth_Some_index ts p e v Ha) as Hi.
    pose proof (OneOf_index_not_None ts e) as Hni.
    rewrite Hi in Hni.
    exfalso.
    apply Hni.
    exact H.
  - reflexivity.
Qed.

End CoqLoad_59a4bbacea3c.
