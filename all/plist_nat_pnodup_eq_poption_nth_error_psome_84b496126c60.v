(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_25_theories_Data_PList.v
   Target lemma: pNoDup_nth_error_unique
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_84b496126c60.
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

Lemma nth_error_in :
  forall (ls : plist T) (n : nat) (x : T),
    nth_error ls n = pSome x ->
    pIn x ls.
Proof.
  induction ls as [|a ls IH]; intros [|n] x H; simpl in *.
  - discriminate.
  - discriminate.
  - inversion H; subst. left. reflexivity.
  - right. apply IH with (n := n). exact H.
Qed.

End BasicLemmas.

Section RelDecLemmas.

Context {T : Type}.

Context {ED : RelDec (@eq T)}.

Context {EDC : @RelDec_Correct T (@eq T) ED}.

End RelDecLemmas.

Section BoolScanLemmas.

Variable T : Type.

End BoolScanLemmas.

Section NoDupLemmas.

Variable T : Type.


(* Extracted target lemma. *)
Lemma pNoDup_nth_error_unique :
  forall (ls : plist T) (n m : nat) (x : T),
    pNoDup ls ->
    nth_error ls n = pSome x ->
    nth_error ls m = pSome x ->
    n = m.
Proof.
  induction ls as [|a ls IH]; intros n m x Hnd Hn Hm.
  - destruct n; simpl in Hn; discriminate.
  - inversion Hnd as [|a' ls' Hnot Htail]; subst.
    destruct n as [|n]; destruct m as [|m]; simpl in *.
    + reflexivity.
    + exfalso.
      inversion Hn; subst.
      apply Hnot.
      eapply nth_error_in.
      exact Hm.
    + exfalso.
      inversion Hm; subst.
      apply Hnot.
      eapply nth_error_in.
      exact Hn.
    + apply f_equal.
      eapply IH; eauto.
Qed.

End NoDupLemmas.
End CoqLoad_84b496126c60.
