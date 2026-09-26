(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_25_theories_Data_PList.v
   Target lemma: plist_eqb_sym
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_efad89b6df9f.
Require Import ExtLib.Structures.Functor.

Require Import ExtLib.Structures.Applicative.

Require Import ExtLib.Data.POption.

Require Import ExtLib.Data.PPair.

Require Import ExtLib.Core.RelDec.

Require Import ExtLib.Tactics.Consider.

Require Import ExtLib.Tactics.Injection.

Require Import Coq.Bool.Bool.

Require Import Coq.Arith.Arith.

Set Implicit Arguments.

Set Universe Polymorphism.

Inductive plist (T : Type) : Type :=
| pnil : plist T
| pcons : T -> plist T -> plist T.

Arguments pnil {T}.

Arguments pcons {T} _ _.

Fixpoint pIn {T : Type} (a : T) (l : plist T) : Prop :=
  match l with
  | pnil => False
  | pcons b m => b = a \/ pIn a m
  end.

Fixpoint fold_left {T U : Type} (f : T -> U -> U) (acc : U) (ls : plist T) : U :=
  match ls with
  | pnil => acc
  | pcons l ls => fold_left f (f l acc) ls
  end.

Definition tl {T : Type} (ls : plist T) : plist T :=
  match ls with
  | pnil => ls
  | pcons _ ls => ls
  end.

Fixpoint inb {T : Type} {RelDecA : RelDec (@eq T)} (x : T) (lst : plist T) : bool :=
  match lst with
  | pnil => false
  | pcons l ls => if x ?[ eq ] l then true else inb x ls
  end.

Fixpoint plist_eqb {T : Type} {RelDecA : RelDec (@eq T)} (ls rs : plist T) : bool :=
  match ls, rs with
  | pnil, pnil => true
  | pcons l ls, pcons r rs =>
      if l ?[ eq ] r then plist_eqb ls rs else false
  | _, _ => false
  end.

Fixpoint allb {T : Type} (p : T -> bool) (lst : plist T) : bool :=
  match lst with
  | pnil => true
  | pcons l ls => if p l then allb p ls else false
  end.

Fixpoint fold_right {T U : Type} (f : T -> U -> U) (ls : plist T) (rr : U) : U :=
  match ls with
  | pnil => rr
  | pcons l ls => f l (fold_right f ls rr)
  end.

Fixpoint split {A B : Type} (lst : plist (pprod A B)) : plist A * plist B :=
  match lst with
  | pnil => (pnil, pnil)
  | pcons (ppair x y) tl =>
      let (left, right) := split tl in (pcons x left, pcons y right)
  end.

Inductive pNoDup {T : Type} : plist T -> Prop :=
| pNoDup_nil : pNoDup pnil
| pNoDup_cons :
    forall (x : T) (l : plist T), ~ pIn x l -> pNoDup l -> pNoDup (pcons x l).

Definition hd {T : Type} (ls : plist T) : poption T :=
  match ls with
  | pnil => pNone
  | pcons x _ => pSome x
  end.

Fixpoint app {T : Type} (ls ls' : plist T) : plist T :=
  match ls with
  | pnil => ls'
  | pcons l ls => pcons l (app ls ls')
  end.

Fixpoint fmap_plist {T U : Type} (f : T -> U) (ls : plist T) : plist U :=
  match ls with
  | pnil => pnil
  | pcons l ls => pcons (f l) (fmap_plist f ls)
  end.

Fixpoint length {T : Type} (ls : plist T) : nat :=
  match ls with
  | pnil => 0
  | pcons _ ls' => S (length ls')
  end.

Fixpoint ap_plist {T U : Type} (fs : plist (T -> U)) (xs : plist T) : plist U :=
  match fs with
  | pnil => pnil
  | pcons f fs => app (fmap_plist f xs) (ap_plist fs xs)
  end.

Fixpoint nth_error {T : Type} (ls : plist T) (n : nat) : poption T :=
  match n, ls with
  | 0, pcons l _ => pSome l
  | S n, pcons _ ls => nth_error ls n
  | _, _ => pNone
  end.

Fixpoint anyb {T : Type} (p : T -> bool) (ls : plist T) : bool :=
  match ls with
  | pnil => false
  | pcons l ls0 => if p l then true else anyb p ls0
  end.

Fixpoint nodup {T : Type} {RelDecA : RelDec (@eq T)} (lst : plist T) : bool :=
  match lst with
  | pnil => true
  | pcons l ls => andb (negb (inb l ls)) (nodup ls)
  end.

Definition Functor_plist : Functor plist :=
  {| fmap := @fmap_plist |}.

Existing Instance Functor_plist.

Definition Applicative_plist : Applicative plist :=
  {| pure := fun _ val => pcons val pnil; ap := @ap_plist |}.

Section BasicLemmas.

Variable T : Type.

End BasicLemmas.

Section RelDecLemmas.

Context {T : Type}.

Context {ED : RelDec (@eq T)}.

Context {EDC : @RelDec_Correct T (@eq T) ED}.

Lemma plist_eqb_true_iff :
  forall (xs ys : plist T),
    plist_eqb xs ys = true <-> xs = ys.
Proof.
  intros xs ys.
  split.
  - intro Htrue.
    revert ys Htrue.
    induction xs as [|x xs1 IH]; intros ys Htrue; destruct ys as [|y ys1]; simpl in Htrue.
    + reflexivity.
    + discriminate.
    + discriminate.
    + destruct (x ?[ eq ] y) eqn:Hxy; try discriminate Htrue.
      apply (proj1 (rel_dec_correct x y)) in Hxy.
      subst y.
      apply (IH ys1) in Htrue.
      subst ys1.
      reflexivity.
  - intro Heq.
    subst ys.
    induction xs as [|x xs1 IH]; simpl.
    + reflexivity.
    + assert (Hxx : x ?[ eq ] x = true).
      { apply (proj2 (rel_dec_correct x x)); reflexivity. }
      rewrite Hxx.
      apply IH.
Qed.

Lemma plist_eqb_refl :
  forall (xs : plist T),
    plist_eqb xs xs = true.
Proof.
  intro xs.
  apply (proj2 (plist_eqb_true_iff xs xs)).
  reflexivity.
Qed.


(* Extracted target lemma. *)
Lemma plist_eqb_sym :
  forall (xs ys : plist T),
    plist_eqb xs ys = plist_eqb ys xs.
Proof.
  intros xs ys.
  destruct (plist_eqb xs ys) eqn:Hxy.
  - apply plist_eqb_true_iff in Hxy.
    subst ys.
    rewrite plist_eqb_refl.
    reflexivity.
  - destruct (plist_eqb ys xs) eqn:Hyx.
    + apply plist_eqb_true_iff in Hyx.
      subst ys.
      rewrite plist_eqb_refl in Hxy.
      discriminate.
    + reflexivity.
Qed.

End RelDecLemmas.
End CoqLoad_efad89b6df9f.
