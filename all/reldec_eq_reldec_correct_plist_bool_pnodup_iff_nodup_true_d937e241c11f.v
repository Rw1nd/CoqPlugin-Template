(* Source: extracted_lemmas-gpt/ExtLib/ExtLib_25_theories_Data_PList.v
   Target lemma: nodup_true_iff
   Each candidate has a private module to avoid Loaddep name collisions. *)
Module CoqLoad_d937e241c11f.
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

Lemma inb_true_iff :
  forall (x : T) (ls : plist T),
    inb x ls = true <-> pIn x ls.
Proof.
  intro x.
  induction ls as [|a ls IH]; simpl.
  - split.
    + discriminate.
    + contradiction.
  - destruct (x ?[ eq ] a) eqn:Hxa.
    + split.
      * intro H.
        left.
        symmetry.
        apply (proj1 (rel_dec_correct x a)).
        exact Hxa.
      * intro H'. reflexivity.
    + split.
      * intro H. right. apply (proj1 IH). exact H.
      * intro H. destruct H as [H | H].
        { exfalso.
          assert (Htrue : x ?[ eq ] a = true).
          { apply (proj2 (rel_dec_correct x a)).
            symmetry. exact H. }
          rewrite Htrue in Hxa. discriminate.
        }
        { apply (proj2 IH). exact H. }
Qed.

Lemma inb_false_iff :
  forall (x : T) (ls : plist T),
    inb x ls = false <-> ~ pIn x ls.
Proof.
  intros x ls.
  split.
  - intro Hfalse.
    intro Hin.
    apply (proj2 (inb_true_iff x ls)) in Hin.
    rewrite Hin in Hfalse.
    discriminate.
  - intro Hnot.
    destruct (inb x ls) eqn:Hinb.
    + exfalso.
      apply Hnot.
      apply (proj1 (inb_true_iff x ls)).
      exact Hinb.
    + reflexivity.
Qed.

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


(* Extracted target lemma. *)
Lemma nodup_true_iff :
  forall (ls : plist T),
    nodup ls = true <-> pNoDup ls.
Proof.
  induction ls as [|a ls IH]; simpl.
  - split.
    + intro H; constructor.
    + intro H; reflexivity.
  - split.
    + intro H.
      apply andb_true_iff in H.
      destruct H as [Hnot Hnod].
      apply negb_true_iff in Hnot.
      constructor.
      * apply (proj1 (inb_false_iff a ls)).
        exact Hnot.
      * apply (proj1 IH).
        exact Hnod.
    + intro H.
      inversion H as [|x l Hnot Hnd]; subst.
      assert (Hinb : inb a ls = false).
      { apply (proj2 (inb_false_iff a ls)).
        exact Hnot. }
      rewrite Hinb.
      simpl.
      apply (proj2 IH).
      exact Hnd.
Qed.

End NoDupBooleanLemmas.
End CoqLoad_d937e241c11f.
