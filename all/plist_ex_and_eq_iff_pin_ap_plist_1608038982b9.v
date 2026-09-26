(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_25_theories_Data_PList.v
   Target lemma: pIn_ap_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_1608038982b9.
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

Lemma pIn_app_iff :
  forall (x : T) (xs ys : plist T),
    pIn x (app xs ys) <-> pIn x xs \/ pIn x ys.
Proof.
  intros x xs.
  induction xs as [|a xs IH]; intro ys; simpl.
  - split.
    + intro H. right. exact H.
    + intros [H | H].
      * contradiction.
      * exact H.
  - split.
    + intros [H | H].
      * left. left. exact H.
      * apply IH in H. destruct H as [H | H].
        { left. right. exact H. }
        { right. exact H. }
    + intros [[H | H] | H].
      * left. exact H.
      * right. apply IH. left. exact H.
      * right. apply IH. right. exact H.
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

End NoDupLemmas.

Section NoDupBooleanLemmas.

Context {T : Type}.

Context {ED : RelDec (@eq T)}.

Context {EDC : @RelDec_Correct T (@eq T) ED}.

End NoDupBooleanLemmas.

Section FmapLemmas.

Variables T U V : Type.

Lemma pIn_fmap_iff :
  forall (f : T -> U) (ls : plist T) (y : U),
    pIn y (fmap_plist f ls) <-> exists x, pIn x ls /\ f x = y.
Proof.
  intros f ls.
  induction ls as [|a ls IH]; intro y; simpl.
  - split.
    + intro H. contradiction.
    + intros [x [Hx _]]. contradiction.
  - split.
    + intro H.
      destruct H as [H | H].
      * exists a. split.
        { left. reflexivity. }
        { exact H. }
      * apply IH in H.
        destruct H as [x [Hx Hy]].
        exists x. split.
        { right. exact Hx. }
        { exact Hy. }
    + intros [x [[Hx | Hx] Hy]].
      * subst x. left. exact Hy.
      * right. apply IH. exists x. split; assumption.
Qed.

End FmapLemmas.

Section ApplicativeLemmas.

Variables T U : Type.


(* Extracted target lemma. *)
Lemma pIn_ap_iff :
  forall (fs : plist (T -> U)) (xs : plist T) (y : U),
    pIn y (ap_plist fs xs) <->
    exists g, exists x, pIn g fs /\ pIn x xs /\ g x = y.
Proof.
  induction fs as [|g fs IH]; intros xs y; simpl.
  - split.
    + intro H. contradiction.
    + intros [h [x [Hh _]]]. contradiction.
  - rewrite pIn_app_iff.
    split.
    + intro H.
      destruct H as [H | H].
      * apply pIn_fmap_iff in H.
        destruct H as [x [Hx Hy]].
        exists g, x.
        split.
        { left. reflexivity. }
        split.
        { exact Hx. }
        { exact Hy. }
      * apply IH in H.
        destruct H as [h [x [Hh [Hx Hy]]]].
        exists h, x.
        split.
        { right. exact Hh. }
        split.
        { exact Hx. }
        { exact Hy. }
    + intros [h [x [Hh [Hx Hy]]]].
      destruct Hh as [Hh | Hh].
      * subst h.
        left.
        apply pIn_fmap_iff.
        exists x.
        split; assumption.
      * right.
        apply IH.
        exists h, x.
        split; [exact Hh |].
        split; assumption.
Qed.

End ApplicativeLemmas.
End CoqLoad_1608038982b9.
